module

public import Heat.Flows.UnitNormalSnapshot

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Spatial
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

variable {I : Set ℝ} {u : ℝ → Scalar}

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

lemma radial_basic (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hx : x ∈ B) : Fiber.Basic (Heat.Helmholtz.tangent r s) x (laplacian r) := by
  apply from_labels h hx (Fiber.anaLap (h.first _ hx))
  intro p hp q hq he
  rw [radial_laplacian h ho hp,radial_laplacian h ho hq,he]

lemma transverse_lap (hx : x ∈ B) :
    (space x).lap (Null.germ (h.second x hx)) =
      Null.germ (intercept_basic h hx 1).ana +
        Null.germ (slope_basic h hx 1).ana * (space x).speed (Null.germ (h.second x hx)) := by
  apply affine
  exact Eventually.of_forall fun y =>
    (sub_add_cancel (drift r s y 1) (slope r s V 1 y*speed s y)).symm

lemma variable_speed (hx : x ∈ B) :
    (space x).fibre (Null.germ (h.first x hx)) (Null.germ (h.second x hx))
      ((space x).speed (Null.germ (h.second x hx))) ≠ 0 := by
  rw [speed_germ,fibre,Null.tangent_germ,Ne,Null.germ_zero]
  exact fun he => varies h hx ⟨speed_analytic (h.second _ hx),he⟩

end Vertical
end Spatial

end Moving
end Heat.Flows
