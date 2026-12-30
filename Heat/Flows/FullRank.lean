module

public import Heat.Flows.Modes

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-- A continuous local parametrization through a point of an open ball stays
in the same connected component of the fibre, after shrinking the interval. -/
theorem curve_in_arc {a b : Scalar} {B : Set Point} {p : Point}
    (ho : IsOpen B) (hp : p ∈ B) {γ : ℝ → Point} {t : ℝ} (he : γ t = p)
    (hc : ∀ᶠ s in 𝓝 t, ContinuousAt γ s)
    (hf : ∀ᶠ s in 𝓝 t, a (γ s) = a p ∧ b (γ s) = b p) :
    ∀ᶠ s in 𝓝 t, γ s ∈ connectedComponentIn (fibre a b B p) p := by
  have hm : ∀ᶠ s in 𝓝 t, γ s ∈ B := hc.self_of_nhds (ho.mem_nhds (he.symm ▸ hp))
  obtain ⟨l,u,hlu,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.and (hm.and hf))
  have hc' : ContinuousOn γ (Ioo l u) := fun s hs => (h hs).1.continuousWithinAt
  have hsub : γ '' Ioo l u ⊆ fibre a b B p := by
    rintro _ ⟨s,hs,rfl⟩
    exact (h hs).2
  have hγ := (isPreconnected_Ioo.image γ hc').subset_connectedComponentIn
    (show p ∈ γ '' Ioo l u from ⟨t,hlu,he⟩) hsub
  filter_upwards [isOpen_Ioo.mem_nhds hlu] with s hs
  exact hγ ⟨s,hs,rfl⟩

namespace Full

def ρ : ℝ := √2
lemma ρ_pos : 0 < ρ := by unfold ρ; positivity
lemma ρ_sq : ρ ^ 2 = 2 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

def alpha (p : Point) : ℝ := exp (p 0) + exp (p 1)
def beta (p : Point) : ℝ := exp (ρ * p 0) + exp (ρ * p 2)
def temperature (t : ℝ) (p : Point) : ℝ := exp t * alpha p + exp (2*t) * beta p

lemma dalpha : Partials alpha (fun p => exp (p 0)) (fun p => exp (p 1)) (fun _ => 0) := by
  unfold alpha
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma dbeta : Partials beta (fun p => ρ * exp (ρ * p 0)) (fun _ => 0)
    (fun p => ρ * exp (ρ * p 2)) := by
  unfold beta
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

theorem eigen_alpha : Eigen alpha 1 := by
  refine ⟨by unfold alpha; fun_prop, fun p => ?_⟩
  have h := dalpha.trace (x := p) (r := exp (p 0)) (s := exp (p 1)) (t := 0)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by simp [coordinate])
  simpa [alpha] using h

theorem eigen_beta : Eigen beta 2 := by
  refine ⟨by unfold beta; fun_prop, fun p => ?_⟩
  have h := dbeta.trace (x := p) (r := ρ^2 * exp (ρ * p 0)) (s := 0)
    (t := ρ^2 * exp (ρ * p 2))
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by simp [coordinate])
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
  rw [h, ρ_sq, beta]
  ring

theorem submersion (p : Point) : regular alpha beta p := by
  intro h
  have he := congrFun h 0
  rw [dalpha.grad,dbeta.grad,cross_apply] at he
  simp [ρ_pos.ne', exp_ne_zero] at he

theorem heat :
    Caloric temperature ∧ ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ p, Spanning temperature I p := by
  have h := two_modes eigen_alpha eigen_beta (by norm_num)
  simp only [one_mul] at h
  exact ⟨h.1,fun I ho hi p => h.2 I ho hi p (submersion p)⟩

theorem gram_formula (p : Point) :
    gram alpha beta p =
      ![exp (p 0)^2 + exp (p 1)^2, ρ * exp (p 0) * exp (ρ*p 0),
        2 * (exp (ρ*p 0)^2 + exp (ρ*p 2)^2)] := by
  rw [gram,dalpha.grad,dbeta.grad,dot₃,dot₃,dot₃]
  funext i
  fin_cases i <;> simp
  · ring
  · ring
  · linear_combination (exp (ρ*p 0)^2 + exp (ρ*p 2)^2) * ρ_sq

/-- Fibre coordinates with x free. The two logarithms have positive arguments
in a neighbourhood of the base point. -/
def curve (p : Point) (t : ℝ) : Point :=
  ![t,log (alpha p - exp t),log (beta p - exp (ρ*t)) / ρ]

lemma curve_self (p : Point) : curve p (p 0) = p := by
  funext i
  fin_cases i <;> simp [curve,alpha,beta,add_sub_cancel_left,ρ_pos.ne']

lemma curve_valid (p : Point) :
    ∀ᶠ t in 𝓝 (p 0), 0 < alpha p - exp t ∧ 0 < beta p - exp (ρ*t) := by
  have ha : ContinuousAt (fun t => alpha p - exp t) (p 0) := by fun_prop
  have hb : ContinuousAt (fun t => beta p - exp (ρ*t)) (p 0) := by fun_prop
  exact (continuousAt_const.eventually_lt ha (by simp [alpha, exp_pos])).and
    (continuousAt_const.eventually_lt hb (by simp [beta, exp_pos]))

lemma curve_cont (p : Point) : ∀ᶠ t in 𝓝 (p 0), ContinuousAt (curve p) t := by
  filter_upwards [curve_valid p] with t ht
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact continuousAt_id
  · exact (show ContinuousAt (fun t => alpha p - exp t) t by fun_prop).log ht.1.ne'
  · exact ((show ContinuousAt (fun t => beta p - exp (ρ*t)) t by
      fun_prop).log ht.2.ne').div_const ρ

lemma curve_exp (p : Point) {t : ℝ}
    (ht : 0 < alpha p - exp t ∧ 0 < beta p - exp (ρ*t)) :
    exp (curve p t 1) = alpha p - exp t ∧ exp (ρ * curve p t 2) = beta p - exp (ρ*t) := by
  simp [curve, mul_div_cancel₀ _ ρ_pos.ne', exp_log ht.1, exp_log ht.2]

lemma curve_fibre (p : Point) :
    ∀ᶠ t in 𝓝 (p 0), alpha (curve p t) = alpha p ∧ beta (curve p t) = beta p := by
  filter_upwards [curve_valid p] with t ht
  obtain ⟨h₁,h₂⟩ := curve_exp p ht
  change exp t + exp (curve p t 1) = _ ∧ exp (ρ*t) + exp (ρ * curve p t 2) = _
  rw [h₁,h₂]
  constructor <;> ring

def rates : Fin 6 → ℝ := ![0,1,ρ,2,1+ρ,2*ρ]

lemma rates_injective : Function.Injective rates := by
  have h₁ : 1 < ρ := by nlinarith [ρ_sq,ρ_pos]
  have h₂ : ρ < 2 := by nlinarith [ρ_sq]
  suffices h : StrictMono rates from h.injective
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [rates] <;> linarith

def coeffs (v p : Point) : Fin 6 → ℝ :=
  ![v 0 * (alpha p)^2 + 2 * v 2 * (beta p)^2 - v ⬝ᵥ gram alpha beta p,
    -2 * v 0 * alpha p, -4 * v 2 * beta p, 2 * v 0, ρ * v 1, 4 * v 2]

lemma expansion (v p : Point) {t : ℝ}
    (ht : 0 < alpha p - exp t ∧ 0 < beta p - exp (ρ*t)) :
    ∑ i, coeffs v p i * exp (rates i * t) =
      v ⬝ᵥ gram alpha beta (curve p t) - v ⬝ᵥ gram alpha beta p := by
  obtain ⟨h₁,h₂⟩ := curve_exp p ht
  rw [gram_formula (curve p t),h₁,h₂,dot₃ v (![_ ,_,_])]
  have h₀ : curve p t 0 = t := rfl
  have he : exp (2*t) = exp t ^ 2 := by rw [two_mul,exp_add,sq]
  have hρ : exp (2*ρ*t) = exp (ρ*t)^2 := by rw [mul_assoc,two_mul,exp_add,sq]
  have hc : exp ((1+ρ)*t) = exp t * exp (ρ*t) := by rw [add_mul,one_mul,exp_add]
  simp [h₀,Fin.sum_univ_succ,coeffs,rates,he,hρ,hc]
  ring

theorem arc_four {B : Set Point} (ho : IsOpen B) {p : Point} (hp : p ∈ B) :
    arcRank alpha beta B p = 4 := by
  apply (rankOn_four_iff (mem_connectedComponentIn (self_mem_fibre hp alpha beta))).mpr
  intro v hv
  have hm := curve_in_arc ho hp (curve_self p) (curve_cont p) (curve_fibre p)
  have hz : ∀ᶠ t in 𝓝 (p 0), ∑ i, coeffs v p i * exp (rates i * t) = 0 := by
    filter_upwards [hm,curve_valid p] with t ht h
    rw [expansion v p h,hv _ ht,sub_self]
  have hc := exp_unique Finset.univ rates (coeffs v p) rates_injective hz
  have h₀ := hc 3 (Finset.mem_univ _)
  have h₁ := hc 4 (Finset.mem_univ _)
  have h₂ := hc 5 (Finset.mem_univ _)
  simp [coeffs, ρ_pos.ne'] at h₀ h₁ h₂
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂]

theorem global_four {B : Set Point} (ho : IsOpen B) {p : Point} (hp : p ∈ B) :
    globalRank alpha beta B p = 4 :=
  le_antisymm (rankOn_le_four _ _ _) ((arc_four ho hp) ▸ arcRank_le_globalRank alpha beta B p)

/-- Here rank four is attained at every point of every nonempty open domain. -/
theorem generic_four {B : Set Point} (ho : IsOpen B) (hn : B.Nonempty) :
    IsGreatest (arcRank alpha beta B '' B) 4 := by
  obtain ⟨p,hp⟩ := hn
  exact ⟨⟨p,hp,arc_four ho hp⟩,by rintro _ ⟨x,_,rfl⟩; exact rankOn_le_four _ _ _⟩

theorem class_one (B : Set Point) : Triple B alpha beta (fun _ => 1) 1 2 0 := by
  refine ⟨by norm_num, eigen_alpha.onSet B, eigen_beta.onSet B, ?_, fun x _ => ?_⟩
  · exact ⟨contDiffOn_const,fun x _ => by simp [laplacian,coordinate]⟩
  · apply plane_of_regular (submersion x) (r := 0) (s := 0)
    funext j
    simp [gradient,coordinate]

end Full
end Heat.Flows
