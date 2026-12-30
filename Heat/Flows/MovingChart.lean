module

public import Heat.Flows.MovingIntercept

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

/-- The drift variation of an orthogonal rank-one chart has vanishing
first component. The coefficients of the two affine lines need no
regularity hypotheses. Their analytic pullbacks follow from secants. -/
theorem no_drift (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hx : x ∈ B) : V (pair r s x) 0 = 0 := by
  have hr : gradient r x ≠ 0 := by
    intro he
    exact h.reg x hx (by rw [he]; simp)
  have hs : gradient s x ≠ 0 := by
    intro he
    exact h.reg x hx (by rw [he]; simp)
  have h₀ (i : Fin 2) : ∀ᶠ y in 𝓝 x,
      drift r s y i = intercept r s V i y + slope r s V i y * speed s y :=
    Eventually.of_forall fun _ => (sub_add_cancel _ _).symm
  exact (no_radial_drift (h.first _ hx) (h.second _ hx) hr hs
    ((h.dom.eventually_mem hx).mono ho) (h₀ 0) (h₀ 1) (first_basic h hx) (varies h hx)
    (intercept_basic h hx 0) (slope_basic h hx 0)
    (intercept_basic h hx 1) (slope_basic h hx 1)).self_of_nhds

theorem radial_laplacian (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hx : x ∈ B) : laplacian r x = W (pair r s x) 0 := by
  change drift r s x 0 = _
  rw [(line h hx).2,Pi.add_apply,Pi.smul_apply,no_drift h ho hx,smul_zero,add_zero]

end Vertical
end Spatial

end Moving
end Heat.Flows
