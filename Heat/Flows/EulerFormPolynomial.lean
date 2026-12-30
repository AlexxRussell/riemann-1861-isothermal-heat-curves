module

public import Heat.Flows.EulerFormDegree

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
/-- The exceptional shear admits just four transverse powers. -/
structure Profile (S : Frame K) (x l m n o : K) : Prop where
  cl : Coeff S l
  cm : Coeff S m
  cn : Coeff S n
  co : Coeff S o
  velocity : u S x = l*x+m*x^2+n*x^3+o*x^4

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

theorem polynomial {y z t w : K} (s : Solution S x y t) (f : Solution S x z w)
    (hi : S.R y*S.D z ≠ S.R z*S.D y) : ∃ l m n o, Profile S x l m n o := by
  obtain ⟨k,X,Y,Z,p⟩ := h.reduce s f hi
  obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := h.expansion p
  obtain ⟨y,hy,he⟩ := e.bounded h k
  cases hy with
  | more hl h₁ =>
    cases h₁ with
    | more hm h₂ =>
      cases h₂ with
      | more hn h₃ =>
        cases h₃ with
        | base ho => exact ⟨_,_,_,_,hl,hm,hn,ho,by rw [he]; ring⟩

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
