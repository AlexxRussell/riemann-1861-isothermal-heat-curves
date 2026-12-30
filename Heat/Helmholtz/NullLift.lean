module

public import Heat.Helmholtz.NullSlice

@[expose] public section

/-! Global descent to the horizontal projection on domains with connected vertical fibres. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x y : Point} {f g : Scalar} {B : Set Point} {d : ℝ} {F : Point → ℂ}

def slice (B : Set Point) (w : ℂ) := {t : ℝ | point w t ∈ B}

def ConnectedSlices (B : Set Point) : Prop := ∀ w, IsPreconnected (slice B w)

lemma connected_of_convex (hb : Convex ℝ B) : ConnectedSlices B := by
  intro w
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb' h
  change point w (a • x + b • y) ∈ B
  have he : point w (a • x + b • y) = a • point w x + b • point w y := by
    ext i
    fin_cases i <;> simp [point]
    · linear_combination -w.re*h
    linear_combination -w.im*h
  rw [he]
  exact hb hx hy ha hb' h

lemma vertical_deriv (w : ℂ) (t : ℝ) : HasDerivAt (point w) (axis 2) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [point,axis] using hasDerivAt_const t w.re
  · simpa [point,axis] using hasDerivAt_const t w.im
  simpa [point,axis] using hasDerivAt_id' t

lemma agree (ho : IsOpen B) (hs : ConnectedSlices B) (ha : AnalyticOnNhd ℝ F B)
    (hz : ∀ x ∈ B, D (axis 2) F x = 0)
    (hx : x ∈ B) (hy : y ∈ B) (he : Hol.proj x = Hol.proj y) : F x = F y := by
  let w := Hol.proj x
  have h₁ : point w (x 2) = x := point_proj x
  have h₂ : point w (y 2) = y := by unfold w; rw [he,point_proj]
  have h₃ : x 2 ∈ slice B w := by change point w (x 2) ∈ B; rwa [h₁]
  have h₄ : y 2 ∈ slice B w := by change point w (y 2) ∈ B; rwa [h₂]
  have hv : IsOpen (slice B w) := ho.preimage (continuous_iff_continuousAt.mpr fun t =>
    (vertical_deriv w t).continuousAt)
  have hd (t : ℝ) (ht : t ∈ slice B w) : HasDerivAt (F ∘ point w) 0 t := by
    have h := (ha _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t (vertical_deriv w t)
    exact h.congr_deriv (hz _ ht)
  have h := hv.is_const_of_deriv_eq_zero (hs w)
    (fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt) (fun _ ht => (hd _ ht).deriv) h₃ h₄
  simpa only [Function.comp_apply,h₁,h₂] using h

def descend (B : Set Point) (F : Point → ℂ) (w : ℂ) : ℂ := by
  classical
  exact if h : w ∈ Hol.proj '' B then F h.choose else 0

lemma descend_eq (ho : IsOpen B) (hs : ConnectedSlices B) (ha : AnalyticOnNhd ℝ F B)
    (hz : ∀ x ∈ B, D (axis 2) F x = 0) (hx : x ∈ B) :
    descend B F (Hol.proj x) = F x := by
  have h : Hol.proj x ∈ Hol.proj '' B := ⟨x,hx,rfl⟩
  rw [descend,dite_eq_left h]
  exact agree ho hs ha hz h.choose_spec.1 hx h.choose_spec.2

lemma descend_diff (ho : IsOpen B) (hs : ConnectedSlices B) (ha : AnalyticOnNhd ℝ F B)
    (hz : ∀ x ∈ B, D (axis 2) F x = 0)
    (hc : ∀ x ∈ B, D (axis 1) F x = I • D (axis 0) F x) (hx : x ∈ B) :
    DifferentiableAt ℂ (descend B F) (Hol.proj x) := by
  apply (holomorphic_slice (ha _ hx) (hc _ hx)).congr_of_eventuallyEq
  have hp : ∀ᶠ z in 𝓝 (Hol.proj x), point z (x 2) ∈ B :=
    (has_horizontal _ _).continuousAt.eventually (ho.eventually_mem (by simpa using hx))
  filter_upwards [hp] with z hz'
  simpa only [proj_point] using descend_eq ho hs ha hz hz'

theorem descend_analytic (ho : IsOpen B) (hs : ConnectedSlices B) (ha : AnalyticOnNhd ℝ F B)
    (hz : ∀ x ∈ B, D (axis 2) F x = 0)
    (hc : ∀ x ∈ B, D (axis 1) F x = I • D (axis 0) F x) (hx : x ∈ B) :
    AnalyticAt ℂ (descend B F) (Hol.proj x) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hp : ∀ᶠ z in 𝓝 (Hol.proj x), point z (x 2) ∈ B :=
    (has_horizontal _ _).continuousAt.eventually (ho.eventually_mem (by simpa using hx))
  filter_upwards [hp] with z hz'
  simpa only [proj_point] using descend_diff ho hs ha hz hc hz'

end Heat.Helmholtz.Null
