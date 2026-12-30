module

public import Heat.Flows.ScalarMapRatio

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


variable {P : Patch K} {a u A B Q C y : K}
  (h : Tilt P.frame a u A B Q C y)
include h

lemma Tilt.fixed_offset : P.T (Shear.offset P.frame u A B) = 0 := by
  change P.frame.T _ = 0
  simp [Shear.offset,Derivation.leibniz_div,Derivation.leibniz,
    h.frame.slope,h.frame.basic.tB,h.roots.left,h.roots.right]

lemma Tilt.stable {c x : K} (hc : P.T c = 0) (hx : P.T x = 0) :
    P.T (P.P.walk (c • axis P.E y (Shear.offset P.frame u A B)) x) = 0 := by
  have hl : P.T (P.D x) = 0 := h.frame.basic.preserveD _ hx
  have hr : P.T (P.R x) = 0 := h.frame.basic.preserveR _ hx
  rw [axis,walk_smul,walk_add,walk_add,walk_smul,walk_smul]
  change P.T (c*(P.D x+y*P.T x+(-Shear.offset P.frame u A B)*P.R x)) = 0
  simp [hx,hl,hr,Derivation.leibniz,hc,h.fixed_offset]

end Shear
end Moving
end Heat.Flows
