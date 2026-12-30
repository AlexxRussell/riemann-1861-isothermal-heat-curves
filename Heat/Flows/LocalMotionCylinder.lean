module

public import Heat.Flows.LocalMotionAxis
public import Heat.Helmholtz.Profiles
public import Heat.Flows.LocalMotionFrame
public import Heat.Flows.CylindricalSolutions

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic.Motion
open Heat.Helmholtz
open scoped ContDiff

variable (R : Motion) {B U : Set Point} {f g : Scalar} {x : Point}
    {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal
variable {d p o : Point} {ρ : ℝ}

lemma patch (hd : d ⬝ᵥ d = 1)
    (hr : (Support.radial o d).dist 0 ∘ R.act = Heat.Weighted.r)
    (ha : DistanceLabel (ball p ρ) (.radial o d) 0)
    (h : Transnormal.Surface.Frame (ball p ρ) ((Support.radial o d).dist 0) g
      (fun t => (Support.radial o d).j/t)) :
    Circular.Patch (ball (R.rev.act p) ρ) (g ∘ R.act) := by
  have hm := R.frame h
  have he : (Support.radial o d).j = 1 := by rw [Support.j,hd]; norm_num
  rw [he,R.pull_ball,hr] at hm
  refine ⟨hm,?_⟩
  intro y hy
  rw [← R.pull_ball] at hy
  rw [← hr]
  exact Support.radial_pos (ha.regular _ hy) _

end Quadratic.Motion
end Heat.Flows
