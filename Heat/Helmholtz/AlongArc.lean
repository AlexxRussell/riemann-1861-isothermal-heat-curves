module

public import Heat.Helmholtz.EulerDiagonal
public import Heat.Helmholtz.Arc

@[expose] public section

/-! If the Gram matrix moves on an affine line along a regular arc,
the reciprocal conformal factor is a sum of two real exponential modes. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


open Flows Matrix

lemma solve_row {X Y U V a b g h k i j : ℝ}
    (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) (hi : i ≠ 0) (hj : j ≠ 0) (hXY : Y ≠ X)
    (he : (b + j*Y/h - (b + j/g)) * (a + i*U/k - (a + i/g)) -
      (a + i*X/h - (a + i/g)) * (b + j*V/k - (b + j/g)) = 0) :
    k = U*((g*Y-h)/(Y-X)) + V*((h-g*X)/(Y-X)) := by
  have hr : (Y-X)*k - (U*(g*Y-h) + V*(h-g*X)) = 0 := by
    calc
      _ = -(g*h*k/(i*j)) * ((b + j*Y/h - (b + j/g)) * (a + i*U/k - (a + i/g)) -
           (a + i*X/h - (a + i/g)) * (b + j*V/k - (b + j/g))) := by field_simp; ring
      _ = 0 := by rw [he,mul_zero]
  have hz := sub_ne_zero.mpr hXY
  field_simp
  linear_combination hr

variable {a b : Scalar} {B : Set Point} {p : Point} {α β : ℝ}

lemma det_along {x y z : Point} (hr : arcRank a b B p ≤ 2)
    (hx : x ∈ arc a b B p) (hy : y ∈ arc a b B p) (hz : z ∈ arc a b B p) :
    (gram a b y 2 - gram a b x 2)*(gram a b z 0 - gram a b x 0) -
      (gram a b y 0 - gram a b x 0)*(gram a b z 2 - gram a b x 2) = 0 := by
  have he : (gram a b y - gram a b x) ⨯₃ (gram a b z - gram a b x) = 0 := by
    by_contra h
    exact (show ¬ (3:ℕ) ≤ 2 by decide) ((three_le_rankOn hx hy hz h).trans hr)
  exact congrFun he 1

def Fct (α t : ℝ) := Real.exp (2*α*t)

def shear (a b : Scalar) (L : ℝ) (x : Point) := gram a b x 2 - L * gram a b x 0

lemma det_shear (L : ℝ) {x y z : Point} (hr : arcRank a b B p ≤ 2)
    (hx : x ∈ arc a b B p) (hy : y ∈ arc a b B p) (hz : z ∈ arc a b B p) :
    (shear a b L y - shear a b L x)*(gram a b z 0 - gram a b x 0) -
      (gram a b y 0 - gram a b x 0)*(shear a b L z - shear a b L x) = 0 := by
  unfold shear
  linear_combination det_along hr hx hy hz

lemma two_wave_of_shear (L : ℝ) {F : ℝ → ℝ} {γ : ℝ → Point} {c d i j : ℝ}
    (hr : arcRank a b B p ≤ 2) (h : α ≠ β) (hi : i ≠ 0) (hj : j ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ arc a b B p ∧ F t ≠ 0 ∧
      gram a b (γ t) 0 = c + i * Fct α t / F t ∧
      shear a b L (γ t) = d + j * Fct β t / F t) :
    TwoWave α β (fun t => F t) := by
  obtain ⟨h₀,n₀,e₀,f₀⟩ := he.self_of_nhds
  simp [Fct] at e₀ f₀
  have hh : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨s,hs,h₁,n₁,e₁,f₁⟩ := (hh.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hne : Fct β s ≠ Fct α s := by
    unfold Fct
    exact fun heq => h ((mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
      (mul_right_cancel₀ hs (Real.exp_injective heq))).symm)
  refine ⟨((F 0*Fct β s-F s)/(Fct β s-Fct α s):ℝ),
    ((F s-F 0*Fct α s)/(Fct β s-Fct α s):ℝ),?_⟩
  filter_upwards [he] with t ht
  obtain ⟨h₂,n₂,e₂,f₂⟩ := ht
  have hd := det_shear L hr h₀ h₁ h₂
  rw [e₀,f₀,e₁,f₁,e₂,f₂] at hd
  have hs := solve_row n₀ n₁ n₂ hi hj hne hd
  unfold Fct at hs ⊢
  unfold wave
  exact_mod_cast hs

lemma two_wave_of_arc {F : ℝ → ℝ} {γ : ℝ → Point} {c d i j : ℝ}
    (hr : arcRank a b B p ≤ 2) (h : α ≠ β) (hi : i ≠ 0) (hj : j ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ arc a b B p ∧ F t ≠ 0 ∧
      gram a b (γ t) 0 = c + i * Fct α t / F t ∧
      gram a b (γ t) 2 = d + j * Fct β t / F t) :
    TwoWave α β (fun t => F t) := by
  apply two_wave_of_shear (γ:=γ) (c:=c) (d:=d) 0 hr h hi hj
  simpa [shear] using he

end Heat.Helmholtz.Hol
