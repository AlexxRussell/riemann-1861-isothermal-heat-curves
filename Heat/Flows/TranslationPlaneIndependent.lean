module

public import Heat.Flows.TranslationPlaneInvariants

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

lemma Regular.determinant (h : P.Regular) (f g b : K) :
    P.F f g b =
      (P.E f*P.Z g-P.Z f*P.E g)*P.N b +
      (P.Z f*P.N g-P.N f*P.Z g)*P.E b +
      (P.N f*P.E g-P.E f*P.N g)*P.Z b := by
  simp only [P.normal,P.angular]
  have he : P.F f g b * (P.n^2+P.m^2) = P.F f g b := by rw [h.unit,mul_one]
  unfold F at he ⊢
  linear_combination -he

lemma Regular.independent (h : P.Regular) (hh : P.frame.Geometry)
    (hf : P.frame.T f = 0) (hg : P.frame.T g = 0) (hb : P.F f g b ≠ 0) :
    P.frame.R f * P.frame.D g - P.frame.R g * P.frame.D f ≠ 0 := by
  intro he
  apply hb
  rw [h.determinant]
  change (P.frame.E f*P.frame.R g-P.frame.R f*P.frame.E g)*P.frame.N b +
    (P.frame.R f*P.frame.N g-P.frame.N f*P.frame.R g)*P.frame.E b +
    (P.frame.N f*P.frame.E g-P.frame.E f*P.frame.N g)*P.frame.R b = 0
  rw [Frame.leaf hf,Frame.leaf hg,hh.angular_eq f,hh.angular_eq g]
  linear_combination
    (-P.frame.y*P.frame.N b+P.frame.B*P.frame.E b+P.frame.a*P.frame.y*P.frame.R b)*he

end Plane

end TranslationODE
end Heat.Flows
