module

public import Heat.Flows.RadialOperator

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace RadialModes
variable {κ μ ν η α β δ A₀ B₀ : ℝ} {l m n : ℝ → ℝ}

structure Chain (J : Set ℝ) (κ μ : ℝ) (l m : ℝ → ℝ) : Prop where
  left : AnalyticOnNhd ℝ l J
  right : AnalyticOnNhd ℝ m J
  step : ∀ s ∈ J, op κ μ l s = m s
  endPoint : ∀ s ∈ J, op κ μ m s = 0
  nonzero : ∀ s ∈ J, l s ≠ 0 ∨ m s ≠ 0

lemma real_root (hj : ∀ s ∈ J, 0 < s) (he : realPart κ μ α 0 = 0) :
    Chain J κ μ (basis α 0 1 0) (fun _ => 0) := by
  refine ⟨fun _ hs => analytic (hj _ hs) _ _ _ _,fun _ _ => analyticAt_const,
    fun _ hs => kernel (hj _ hs) he (by simp [imagPart]),?_,?_⟩
  · intro s _
    simp [op,radial]
  intro s _
  exact Or.inl (by simp [basis])

lemma pair_nonzero (hb : B₀ ≠ 0) (s α β A₀ : ℝ) :
    basis (α+2) β A₀ B₀ s ≠ 0 ∨ basis α β 1 0 s ≠ 0 := by
  by_cases h₀ : cos (β*log s) = 0
  · have hs : sin (β*log s) ≠ 0 := by
      intro h
      have hh := sin_sq_add_cos_sq (β*log s)
      simp [h,h₀] at hh
    left
    rw [basis,h₀,mul_zero,zero_add]
    exact mul_ne_zero (exp_pos _).ne' (mul_ne_zero hb hs)
  right
  simpa [basis] using mul_ne_zero (exp_pos (α*log s)).ne' h₀

lemma complex_root (hj : ∀ s ∈ J, 0 < s) (he : realPart κ μ α β = 0)
    (hi : imagPart κ α β = 0) (hd : 2*α+κ-1 = 0) (hb : 0 < β) :
    ∃ l m, Chain J κ μ l m := by
  let D := 4*(1+β^2)
  have hp : 0 < D := by unfold D; positivity
  have hr : realPart κ μ (α+2) β = 4 := by
    unfold realPart at he ⊢
    linear_combination he + 2 * hd
  have hz : imagPart κ (α+2) β = 4*β := by
    unfold imagPart
    linear_combination β * hd
  refine ⟨basis (α+2) β (1/D) (β/D),basis α β 1 0,fun _ hs => analytic (hj _ hs) _ _ _ _,
    fun _ hs => analytic (hj _ hs) _ _ _ _,?_,fun _ hs => kernel (hj _ hs) he hi,
    fun s _ => pair_nonzero (div_pos hb hp).ne' s _ _ _⟩
  intro s hs
  apply inverse (hj _ hs)
  · rw [hr,hz]
    field_simp
    unfold D
    ring
  rw [hr,hz]
  ring

/-- Two real radial coefficients with no common zero, including when
the indicial equation has no real roots and the radii tend to zero. -/
theorem exists_chain (hj : ∀ s ∈ J, 0 < s) (κ μ : ℝ) : ∃ l m, Chain J κ μ l m := by
  let a := (1-κ)/2
  have hd : 2*a+κ-1 = 0 := by unfold a; ring
  rcases le_or_gt μ (a^2) with h|h
  · refine ⟨_,_,real_root (α := a + √(a^2-μ)) hj ?_⟩
    unfold realPart
    linear_combination Real.sq_sqrt (sub_nonneg.mpr h) + (a + √(a^2-μ))*hd
  let b := √(μ-a^2)
  apply complex_root (α := a) (β := b) hj _ _ hd (Real.sqrt_pos.mpr (sub_pos.mpr h))
  · unfold realPart b
    linear_combination -Real.sq_sqrt (sub_nonneg.mpr h.le) + a*hd
  rw [imagPart,hd,zero_mul]

end RadialModes
end Transnormal
end Heat.Flows
