module

public import Heat.Helmholtz.CylinderOrdinary

@[expose] public section

/-! Reconstruction from the scalar profile and label. There is no free second eigenfunction on the ordinary locus. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


structure Data (s : Spec) (r : Scalar) (G : ℝ → ℝ) (x : Point) : Prop where
  label : AnalyticAt ℝ r x
  profile : AnalyticAt ℝ G (r x)
  ordinary : s.Ordinary G (r x)

namespace Spec

def Distinct (s : Spec) := s.μ ≠ s.ν ∧ s.μ ≠ s.σ ∧ s.ν ≠ s.σ
def Drift (s : Spec) (r : Scalar) (G : ℝ → ℝ) (x : Point) :=
  laplacian r x = s.μ*r x + s.η*s.mode G r x
def Wave (s : Spec) (r : Scalar) (G : ℝ → ℝ) (x : Point) :=
  laplacian (s.mode G r) x = s.ν*s.mode G r x

lemma unshift (s : Spec) (r : Scalar) (G : ℝ → ℝ) :
    shear (s.left G r) (s.mode G r) s.k = r := by
  funext y
  simp [left,shear]

end Spec

namespace Data

variable {s : Spec} {x : Point} {G : ℝ → ℝ} {r : Scalar} (h : Data s r G x)

include h

lemma near : ∀ᶠ y in 𝓝 x, Data s r G y := by
  filter_upwards [h.label.eventually_analyticAt,h.label.continuousAt.eventually
    h.profile.eventually_analyticAt,h.label.continuousAt.eventually
      (Spec.near h.ordinary h.profile)] with y hr hg ho
  exact ⟨hr,hg,ho⟩

lemma energy : s.Energy r (s.mode G r) G x := (Spec.forced h.ordinary).mpr rfl

lemma mode : AnalyticAt ℝ (s.mode G r) x := by
  have ha := (Spec.analyticA h.ordinary h.profile).comp h.label
  have hb := (Spec.analyticB h.ordinary h.profile).comp h.label
  have hw : AnalyticAt ℝ (speedSq r) x := anaDot (anaGrad h.label) (anaGrad h.label)
  exact (hw.sub ha).div hb (Spec.B_ne h.ordinary)

lemma left : AnalyticAt ℝ (s.left G r) x := shear_ana h.label h.mode _
lemma right : AnalyticAt ℝ (s.right G r) x := shear_ana (h.profile.comp h.label) h.mode _

lemma rank (hr : regular r (s.mode G r) x) :
    planeRank (s.left G r) (s.mode G r) (s.right G r) x := by
  apply plane_of_regular ((regular_shear h.label h.mode (-s.k)).mpr hr)
    (r := deriv G (r x)) (s := s.d + s.k * deriv G (r x))
  rw [Spec.right,shear_grad h.label h.mode,shear_grad (h.profile.comp h.label) h.mode,
    Weighted.grad_scalar h.label.differentiableAt h.profile.differentiableAt]
  module

lemma lap_left (hd : s.Drift r G x) (hw : s.Wave r G x) :
    laplacian (s.left G r) x = s.μ*s.left G r x := by
  rw [Spec.left,lap_shear h.label h.mode,shear]
  unfold Spec.Drift Spec.η at hd
  unfold Spec.Wave at hw
  linear_combination hd - s.k*hw

lemma lap_right (hd : s.Drift r G x) (hw : s.Wave r G x) :
    laplacian (s.right G r) x = s.σ*s.right G r x := by
  rw [Spec.right,lap_shear (h.profile.comp h.label) h.mode,shear,
    Weighted.lap_scalar h.label.contDiffAt h.profile.contDiffAt,Function.comp_apply]
  have he := h.energy
  unfold Spec.Energy Spec.rhs Spec.Q Spec.δ speedSq at he
  unfold Spec.Drift at hd
  unfold Spec.Wave at hw
  linear_combination he + deriv G (r x) * hd + s.d * hw

end Data

end Heat.Helmholtz.Cylinder
