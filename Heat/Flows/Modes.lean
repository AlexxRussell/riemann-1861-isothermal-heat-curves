module

public import Heat.Flows.Exponentials

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


variable {ι : Type*} [Fintype ι] {f : ι → Scalar} {r : ι → ℝ}

def modes (r : ι → ℝ) (f : ι → Scalar) (t : ℝ) (x : Point) : ℝ :=
  ∑ i, exp (r i * t) * f i x

lemma partial_sum (hf : ∀ i, Differentiable ℝ (f i)) (c : ι → ℝ) (j : Fin 3) :
    coordinate j (fun x => ∑ i, c i * f i x) =
      (fun x => ∑ i, c i * coordinate j (f i) x) := by
  funext x
  apply coordinate_of_deriv
  exact HasDerivAt.fun_sum (A := fun i u => c i * f i (Function.update x j u))
    (A' := fun i => c i * coordinate j (f i) x)
    (fun i _ => (partial_exists (hf i) j x).const_mul (c i))

theorem grad_sum (hf : ∀ i, Differentiable ℝ (f i)) (c : ι → ℝ) (x : Point) :
    gradient (fun y => ∑ i, c i * f i y) x = ∑ i, c i • gradient (f i) x := by
  funext j
  simp only [gradient, partial_sum hf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem lap_sum (hf : ∀ i, ContDiff ℝ 2 (f i)) (c : ι → ℝ) (x : Point) :
    laplacian (fun y => ∑ i, c i * f i y) x = ∑ i, c i * laplacian (f i) x := by
  have first := partial_sum (fun i => (hf i).differentiable (by decide)) c
  have second (j : Fin 3) := partial_sum (f := fun i => coordinate j (f i))
    (fun i => (partial_smooth (hf i) j).differentiable (by decide)) c j
  simp only [laplacian,Pi.add_apply,first,second,mul_add,Finset.sum_add_distrib]

theorem modes_caloric (h : ∀ i, Eigen (f i) (r i)) : Caloric (modes r f) := by
  constructor
  · intro t
    exact ContDiff.sum (s := Finset.univ)
      (f := fun i x => exp (r i * t) * f i x) fun i _ => contDiff_const.mul (h i).1
  · intro t x
    unfold modes
    rw [lap_sum (fun i => (h i).1) (fun i => exp (r i * t))]
    refine HasDerivAt.fun_sum (A := fun i u => exp (r i * u) * f i x)
      (A' := fun i => exp (r i * t) * laplacian (f i) x) ?_
    intro i _
    rw [(h i).2]
    compute_derivative

theorem modes_spanning_iff (h : ∀ i, ContDiff ℝ 2 (f i)) (hr : Function.Injective r)
    {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (x : Point) :
    Spanning (modes r f) I x ↔
      Module.finrank ℝ (Submodule.span ℝ (range (fun i => gradient (f i) x))) = 2 := by
  have hg (t : ℝ) : gradient (modes r f t) x = ∑ i, exp (r i * t) • gradient (f i) x :=
    grad_sum (fun i => (h i).differentiable (by decide)) _ _
  unfold Spanning
  rw [funext hg, exponential_span ho hi r hr (fun i => gradient (f i) x)]

theorem modes_recover {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hr : Function.Injective r) {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty)
    (v : ι → V) (i : ι) :
    v i ∈ Submodule.span ℝ ((fun t : ℝ => ∑ j, exp (r j * t) • v j) '' I) := by
  rw [exponential_span ho hi r hr v]
  exact Submodule.subset_span (mem_range_self _)

/-- Spatial labels at two points agree exactly when all temperatures in the
given open time interval agree. This assertion includes disconnected fibres. -/
theorem modes_same_fibre (hr : Function.Injective r)
    {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (x y : Point) :
    (∀ t ∈ I, modes r f t x = modes r f t y) ↔ ∀ i, f i x = f i y := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := hi
    have hz : ∀ᶠ u in 𝓝 t, ∑ i, (f i x - f i y) * exp (r i * u) = 0 := by
      filter_upwards [ho.mem_nhds ht] with u hu
      simp only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
      simpa only [modes,mul_comm] using h u hu
    exact fun i => sub_eq_zero.mp (exp_unique Finset.univ r _ hr hz i (Finset.mem_univ i))
  · intro h t _
    simp only [modes,h]

/-- A pair of eigenfunctions with distinct real eigenvalues gives a spanning
heat flow wherever its gradient cross product is nonzero. -/
theorem two_modes {a b : Scalar} {p q : ℝ} (ha : Eigen a p) (hb : Eigen b q)
    (hne : p ≠ q) :
    let u := fun t x => exp (p*t) * a x + exp (q*t) * b x
    Caloric u ∧ ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x, regular a b x → Spanning u I x := by
  let g : Fin 2 → Scalar := ![a,b]
  let ρ : Fin 2 → ℝ := ![p,q]
  have hg (i : Fin 2) : Eigen (g i) (ρ i) := by fin_cases i; exact ha; exact hb
  have hρ : Function.Injective ρ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ρ,hne,hne.symm]
  have he : (fun t x => exp (p*t) * a x + exp (q*t) * b x) = modes ρ g := by
    funext t x
    simp [modes,ρ,g,Fin.sum_univ_two]
  dsimp only
  rw [he]
  refine ⟨modes_caloric hg, fun I ho hi x h => ?_⟩
  rw [modes_spanning_iff (fun i => (hg i).1) hρ ho hi]
  have hr : (fun i => gradient (g i) x) = ![gradient a x,gradient b x] := by
    funext i
    fin_cases i <;> rfl
  rw [hr,Matrix.range_cons_cons_empty]
  exact rank_of_regular h


/-- Every rank-two triple of entire eigenfunctions in Question 9.3 supplies
a spanning solution of the heat equation on each ball where it has rank two. -/
theorem three_modes {a b c : Scalar} {p q r : ℝ} (ha : Eigen a p) (hb : Eigen b q)
    (hc : Eigen c r) (hne : p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    let u := fun t x => exp (p*t) * a x + exp (q*t) * b x + exp (r*t) * c x
    Caloric u ∧ ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x,
      Spanning u I x ↔ planeRank a b c x := by
  let g : Fin 3 → Scalar := ![a,b,c]
  let ρ : Fin 3 → ℝ := ![p,q,r]
  have hg (i : Fin 3) : Eigen (g i) (ρ i) := by fin_cases i; exact ha; exact hb; exact hc
  have hρ : Function.Injective ρ := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ,hne.1,hne.2.1,hne.2.2,hne.1.symm,hne.2.1.symm,hne.2.2.symm]
  have he : (fun t x => exp (p*t) * a x + exp (q*t) * b x + exp (r*t) * c x) =
      modes ρ g := by
    funext t x
    simp [modes,ρ,g,Fin.sum_univ_three]
  dsimp only
  rw [he]
  refine ⟨modes_caloric hg, fun I ho hi x => ?_⟩
  rw [modes_spanning_iff (fun i => (hg i).1) hρ ho hi]
  have hr : (fun i => gradient (g i) x) = ![gradient a x,gradient b x,gradient c x] := by
    funext i
    fin_cases i <;> rfl
  rw [hr,Matrix.range_cons,Matrix.range_cons_cons_empty,Set.singleton_union]
  rfl

end Heat.Flows
