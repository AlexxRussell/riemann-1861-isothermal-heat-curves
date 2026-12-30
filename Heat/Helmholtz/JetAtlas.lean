module

public import Heat.Helmholtz.JetNonzero

@[expose] public section

/-! Real analytic coefficient functions for the two spatial symbols on a scalar chart. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


def density (s : Spec) (r : Scalar) (G : ℝ → ℝ) : Scalar :=
  fun y => (s.Q G (r y))⁻¹ * deriv (deriv G) (r y)

def vector (s : Spec) (r : Scalar) (G : ℝ → ℝ) (i : Fin 3) : Scalar :=
  fun y => density s r G y * (gradient r y i + gradient r y i)

def advanceFn {ι : Type*} (η : ℝ) (C : Fin 3 → Scalar) (A : ι → Scalar) (i : ι × Fin 3) :
    Scalar := fun y => 2 * D (axis i.2) (A i.1) y + η*A i.1 y*C i.2 y

def squareFn (s : Spec) (r : Scalar) (G : ℝ → ℝ) :=
  advanceFn s.η (vector s r G) (vector s r G)

def cubeFn (s : Spec) (r : Scalar) (G : ℝ → ℝ) :=
  advanceFn s.η (vector s r G) (squareFn s r G)

def Realizes {ι : Type*} (A : ι → Scalar) (U : ι → germs p) :=
  ∀ i, ∃ h : AnalyticAt ℝ (A i) p, U i = Null.atPoint h

lemma Realizes.next {ι : Type*} {C : Fin 3 → Scalar} {A : ι → Scalar}
    {X : Fin 3 → germs p} {Y : ι → germs p} (hc : Realizes C X) (ha : Realizes A Y)
    (η : ℝ) : Realizes (advanceFn η C A) (advance η X Y) := by
  rintro ⟨i,j⟩
  obtain ⟨hi,hY⟩ := ha i
  obtain ⟨hj,hX⟩ := hc j
  refine ⟨(analyticAt_const.mul (anaD hi (axis j))).add
    ((analyticAt_const.mul hi).mul hj),?_⟩
  rw [advance,expand,hY,hX,value,←map_ofNat (const p) 2]
  rfl

lemma density_at (h : Solution s r G p) :
    ∃ hd : AnalyticAt ℝ (density s r G) p, weight h.field = Null.atPoint hd := by
  have hq := (Spec.analyticQ h.data.profile s).comp h.data.label
  have hi := hq.inv h.data.ordinary.2
  refine ⟨hi.mul (h.data.profile.deriv.deriv.comp h.data.label),?_⟩
  have hv : Null.atPoint hi * pressure s h.field.F = 1 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [h.data.near] with y hy
    exact inv_mul_cancel₀ hy.ordinary.2
  have hx : h.field.qinv = Null.atPoint hi := by
    calc
      _ = h.field.qinv * (Null.atPoint hi * pressure s h.field.F) := by rw [hv,mul_one]
      _ = _ := by rw [mul_left_comm,h.field.invert,mul_one]
  rw [weight,hx]
  rfl

lemma vector_at (h : Solution s r G p) : Realizes (vector s r G) (coupling h.field h.field) := by
  intro i
  obtain ⟨hd,he⟩ := density_at h
  have hi := anaCoord (anaGrad h.data.label) i
  refine ⟨hd.mul (hi.add hi),?_⟩
  have hh : Line.grad h.field.r = pack (anaGrad h.data.label) := grad_at h.data.label
  rw [coupling,he,hh]
  rfl

lemma square_at (h : Solution s r G p) : Realizes (squareFn s r G) h.field.quad :=
  (vector_at h).next (vector_at h) _

lemma cube_at (h : Solution s r G p) : Realizes (cubeFn s r G) h.field.cubic :=
  (vector_at h).next (square_at h) _

end Heat.Helmholtz.ScalarJet
