module

public import Heat.Flows.UnitNormalChart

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

/-- Transnormal rigidity for an orthogonal rank-one chart carrying
a spanning classical heat solution. The conclusion gives both
isoparametric equations as actual analytic germs. -/
theorem sheet (H : Snapshot.System B I r s u)
    (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0) (hx : x ∈ B)
    (hm : Depends r (speed r) x) : Sheet r x := by
  have hr := h.first _ hx
  have hs := h.second _ hx
  have nr : gradient r x ≠ 0 := fun he => h.reg x hx (by rw [he];simp)
  have ns : gradient s x ≠ 0 := fun he => h.reg x hx (by rw [he];simp)
  have oo := (h.dom.eventually_mem hx).mono ho
  refine ⟨hr,nr,hm,depends hr (Fiber.anaLap hr) nr ?_⟩
  obtain ⟨t,ht,v,hv,htv⟩ := Snapshot.spanning_pair (H.spans x hx)
  have hf := H.analytic t ht x hx
  have hg := H.analytic v hv x hx
  have h₁ : Z r s (u t) x = 0 :=
    (to_basic h.dom h.first h.second (H.analytic t ht) hx (H.basic t ht)).zero
  have h₂ : Z r s (u v) x = 0 :=
    (to_basic h.dom h.first h.second (H.analytic v hv) hx (H.basic v hv)).zero
  obtain ⟨w,hw⟩ := scale hr nr
  rw [← laplacian_germ]
  refine (space x).isoparametric real (perpendicular hr hs oo) hw ?_
    (transverse_lap h hx) ?_ (variable_speed h hx) ?_
    (horizontal hr hs (intercept_basic h hx 1)) (horizontal hr hs (slope_basic h hx 1))
    (perp_speed hr hs hm oo) (stable H h.first h.second hx ht) (stable H h.first h.second hx hv)
    (determinant hr hs hf hg (h.reg _ hx) htv h₁ h₂)
  · rw [speed_germ]
    exact Null.germ_ne _ (dot_ne ns)
  · rw [speed_germ]
    exact horizontal hr hs (first_basic h hx)
  · rw [laplacian_germ]
    exact horizontal hr hs (radial_basic h ho hx)

end Vertical
end Spatial

end Moving
end Heat.Flows
