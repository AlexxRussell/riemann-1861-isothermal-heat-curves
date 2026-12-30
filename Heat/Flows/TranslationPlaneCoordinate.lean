module

public import Heat.Flows.TranslationPlaneSpeed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Plane
variable {P : Plane K}
variable (h : P.Height r)
include h

lemma Height.log (hg : P.frame.Geometry)
    (hx : P.X P.scale = P.scale*P.X b) (hy : P.Y P.scale = P.scale*P.Y b)
    (hz : P.Z b = 0) :
    P.frame.D b = 1 ∧ P.frame.T b = 0 ∧ P.frame.lap b = P.scale^2 * P.frame.w := by
  refine hg.label hz ?_ ?_
  · apply mul_left_cancel₀ h.scale_ne
    change P.scale*P.N b = P.scale*P.B
    rw [← h.normal,P.normal,P.normal,hx,hy]
    ring
  apply mul_left_cancel₀ h.scale_ne
  change P.scale*P.E b = P.scale*P.turn
  rw [← h.angular,P.angular,P.angular,hx,hy]
  ring

omit h in
lemma Regular.constant_frame (h : P.Regular) (hh : P.frame.Geometry)
    (hr : P.frame.R f = 0) (ht : P.frame.T f = 0) (hd : P.frame.D f = 0) :
    P.X f = 0 ∧ P.Y f = 0 ∧ P.Z f = 0 := by
  have hn : P.N f = 0 := by change P.frame.N f = 0; rw [Frame.leaf ht,hr,hd]; ring
  have he : P.E f = 0 := by change P.frame.E f = 0; rw [hh.angular_eq f,hd,mul_zero]
  rw [P.normal] at hn
  rw [P.angular] at he
  refine ⟨?_,?_,hr⟩
  · linear_combination P.n*hn - P.m*he - P.X f*h.unit
  linear_combination P.m*hn + P.n*he - P.Y f*h.unit

end Plane

end TranslationODE
end Heat.Flows
