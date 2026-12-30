module

public import Heat.Helmholtz.CylinderBochner

@[expose] public section

/-! A second-order equation for the scalar label replaces the third-order Laplacian of the reconstructed mode. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


def Spec.balance (s : Spec) (r : Scalar) (G : ℝ → ℝ) (x : Point) :=
  let b := s.mode G r
  let A := s.A G
  let C := s.B G
  2 * normHessian r x + 2 * s.μ * speedSq r x +
    2 * (s.η - deriv C (r x)) * (gradient r x ⬝ᵥ gradient b x) -
    (deriv (deriv A) (r x) + deriv (deriv C) (r x) * b x) * speedSq r x -
    (deriv A (r x) + deriv C (r x) * b x) * laplacian r x -
    s.ν * C (r x) * b x

variable {s : Spec} {r : Scalar} {G : ℝ → ℝ} {x : Point}

lemma Data.kinetic (h : Data s r G x) :
    speedSq r =ᶠ[𝓝 x] fun y => (s.A G ∘ r) y + (s.B G ∘ r) y * s.mode G r y := by
  filter_upwards [h.near] with y hy
  exact (Spec.solves hy.ordinary).mp hy.energy

lemma Data.grad_drift (h : Data s r G x) (hd : ∀ᶠ y in 𝓝 x, s.Drift r G y) :
    gradient (laplacian r) x = s.μ • gradient r x + s.η • gradient (s.mode G r) x := by
  have he : laplacian r =ᶠ[𝓝 x] fun y => s.μ*r y + s.η*s.mode G r y + 0 :=
    hd.mono fun _ hy => hy.trans (add_zero _).symm
  rw [grad_congr he,grad_affine h.label.differentiableAt h.mode.differentiableAt]

lemma Data.balance_identity (h : Data s r G x) (hd : ∀ᶠ y in 𝓝 x, s.Drift r G y) :
    s.balance r G x = s.B G (r x) * (laplacian (s.mode G r) x - s.ν*s.mode G r x) := by
  have ha := Spec.analyticA h.ordinary h.profile
  have hc := Spec.analyticB h.ordinary h.profile
  have hm : AnalyticAt ℝ (fun z => (s.B G ∘ r) z * s.mode G r z) x := (hc.comp h.label).mul h.mode
  have he := lap_congr h.kinetic
  rw [bochner h.label,h.grad_drift hd,
    Weighted.lap_add (ha.comp h.label).contDiffAt hm.contDiffAt,
    Weighted.lap_mul (hc.comp h.label).contDiffAt h.mode.contDiffAt,
    Weighted.lap_scalar h.label.contDiffAt ha.contDiffAt,
    Weighted.lap_scalar h.label.contDiffAt hc.contDiffAt,
    Weighted.grad_scalar h.label.differentiableAt hc.differentiableAt,
    Function.comp_apply,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_dotProduct] at he
  simp only [smul_eq_mul] at he
  dsimp only [Spec.balance,speedSq]
  linear_combination he

theorem Data.balance_iff (h : Data s r G x) (hd : ∀ᶠ y in 𝓝 x, s.Drift r G y) :
    s.balance r G x = 0 ↔ s.Wave r G x := by
  rw [h.balance_identity hd,mul_eq_zero,or_iff_right (Spec.B_ne h.ordinary),sub_eq_zero]
  rfl

end Heat.Helmholtz.Cylinder
