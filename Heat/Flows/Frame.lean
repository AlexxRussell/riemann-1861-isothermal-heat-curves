module

public import Heat.Flows.Inverse

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

def tripleMap (a b c : Scalar) (p : Point) := ![a p,b p,c p]

variable {B : Set Point} {p : Point} {a b c : Scalar}

lemma triple_smooth (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hc : ContDiffAt ℝ 2 c p) : ContDiffAt ℝ 2 (tripleMap a b c) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem triple_deriv (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hc : ContDiffAt ℝ 2 c p) (v : Point) :
    fderiv ℝ (tripleMap a b c) p v =
      ![gradient a p ⬝ᵥ v,gradient b p ⬝ᵥ v,gradient c p ⬝ᵥ v] := by
  have hd := ((triple_smooth ha hb hc).differentiableAt (by decide)).hasFDerivAt
  have h (i : Fin 3) :
      fderiv ℝ (fun x => tripleMap a b c x i) p v = fderiv ℝ (tripleMap a b c) p v i := by
    have hi := ((hasFDerivAt_apply (𝕜 := ℝ) i (tripleMap a b c p)).comp p hd).fderiv
    simp only [Function.comp_def] at hi
    exact congrArg (fun L : Point →L[ℝ] ℝ => L v) hi
  funext i
  rw [← h i]
  fin_cases i
  · exact derivative_dot (ha.differentiableAt (by decide)) v
  · exact derivative_dot (hb.differentiableAt (by decide)) v
  · exact derivative_dot (hc.differentiableAt (by decide)) v

lemma perpendicular_triple {u v w x : Point} (hr : w ⬝ᵥ (u ⨯₃ v) ≠ 0)
    (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) (hw : w ⬝ᵥ x = 0) : x = 0 := by
  have hh : (u ⨯₃ v) ⨯₃ x = 0 := by rw [cross_cross_eq_smul_sub_smul,hu,hv];simp
  have h : w ⨯₃ ((u ⨯₃ v) ⨯₃ x) = 0 := by rw [hh,map_zero]
  rw [cross_cross_eq_smul_sub_smul',hw,dotProduct_comm _ w,zero_smul,zero_sub,neg_eq_zero,
    smul_eq_zero] at h
  exact h.resolve_left hr

theorem triple_invertible (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hc : ContDiffAt ℝ 2 c p)
    (hr : gradient c p ⬝ᵥ (gradient a p ⨯₃ gradient b p) ≠ 0) :
    ∃ L : Point ≃L[ℝ] Point, HasFDerivAt (tripleMap a b c) (L : Point →L[ℝ] Point) p := by
  let d := fderiv ℝ (tripleMap a b c) p
  have hk : LinearMap.ker d.toLinearMap = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change fderiv ℝ (tripleMap a b c) p v = 0 at hv
    rw [triple_deriv ha hb hc] at hv
    exact perpendicular_triple hr (congrFun hv 0) (congrFun hv 1) (congrFun hv 2)
  have hs : LinearMap.range d.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective d hk hs,
    ((triple_smooth ha hb hc).differentiableAt (by decide)).hasFDerivAt⟩

lemma apply_grad (p : Point) (i : Fin 3) : gradient (fun x => x i) p = Pi.single i 1 := by
  apply dotProduct_eq
  intro v
  rw [← derivative_dot (by fun_prop : DifferentiableAt ℝ (fun x : Point => x i) p),
    (hasFDerivAt_apply (𝕜 := ℝ) i p).fderiv]
  simp

theorem regular_coordinate (hr : regular a b p) :
    ∃ i : Fin 3, gradient (fun x => x i) p ⬝ᵥ (gradient a p ⨯₃ gradient b p) ≠ 0 := by
  have hi : ∃ i : Fin 3, (gradient a p ⨯₃ gradient b p) i ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  obtain ⟨i,hi⟩ := hi
  exact ⟨i,by simpa [apply_grad] using hi⟩


end Heat.Flows
