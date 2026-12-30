module

public import Heat.Flows.ShearWeightCompareSlice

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


namespace Exceptional
/-- Three consecutive transitions in the Laplace orbit. -/
structure Chain (S : Frame K) (x : K) (P : Table K) (a b c d : Slice K) : Prop
    extends System S x P where
  ab : Step S P a b
  bc : Step S P b c
  cd' : Step S P c d
  rank : (D S a.a+x*D S a.b)*b.b ≠ (D S b.a+x*D S b.b)*a.b

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

theorem chain {y z w t : K} (hy : Solution S x y z) (hz : Solution S x z w)
    (hw : Solution S x w t) (hi : S.R y*S.D z ≠ S.R z*S.D y) :
    ∃ P a b c d, Chain S x P a b c d := by
  obtain ⟨a,ha,rfl⟩ := h.slice hy.left
  obtain ⟨b,hb,rfl⟩ := h.slice hz.left
  obtain ⟨c,hc,rfl⟩ := h.slice hw.left
  obtain ⟨d,hd,rfl⟩ := h.slice hw.right
  obtain ⟨P,k⟩ := h.table ha hb hc hy hz hi
  exact ⟨_,_,_,_,_,k,k.step ha hb hy,k.step hb hc hz,k.step hc hd hw,h.coeffs ha hb hi⟩

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
