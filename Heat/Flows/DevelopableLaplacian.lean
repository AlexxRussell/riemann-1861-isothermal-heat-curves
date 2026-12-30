module

public import Heat.Flows.DevelopablePrincipal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Plane

variable (F : Plane K)

def drift (r : K) := F.P ((F.l+F.a)/F.s)+F.L (-F.a)+
  (F.q-F.a)*(-F.a)+F.p*((F.l+F.a)/F.s)-r*F.l
def lap (r x : K) :=
  F.P (F.P x)+F.L (F.L x)+(F.q-F.a)*F.L x+F.p*F.P x-r*F.V x

end Plane

namespace Laws

variable {F : Plane K} (h : Laws F)
include h

lemma expanded {x : K} (r : K) (hx : F.δ (F.δ x) = 0) :
    F.lap r x = (1+1/F.s^2)*F.D (F.D x)+2*F.B*F.D (F.δ x)+F.G*F.D x+F.drift r*F.δ x := by
  have hp := second h.dir (h.commute x) hx
  have hl := second (ruling (F := F)) (h.commute x) hx
  have hv : F.V x = F.l*F.δ x := by rw [F.δ_apply,mul_inv_cancel_left₀ h.nz]
  rw [h.slope] at hp
  rw [Derivation.map_one_eq_zero] at hl
  rw [Plane.lap,hp,hl,hv,h.dir x,ruling x,Plane.B,Plane.G,Plane.drift]
  have hs := h.width
  field_simp
  ring

lemma affine {x : K} (hx : F.δ (F.δ x) = 0) : F.δ (F.δ (F.D x)) = 0 := by
  rw [h.commute,h.commute,hx,map_zero]

end Laws

end Developable
end Moving
end Heat.Flows
