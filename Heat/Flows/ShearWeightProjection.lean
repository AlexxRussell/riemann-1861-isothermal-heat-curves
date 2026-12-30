module

public import Heat.Flows.ShearWeightEquation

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
def projected (S : Frame K) (x l m n o : K) (a b : Slice K) : Table K where
  l := l
  m := m
  n := n
  o := o
  d := p S x+n
  t := b.a/a.b
  z := (b.b+l*D S a.a)/a.b
  i := l*W S o 1 a.b/a.b
  j := ((p S x+n)*D S a.a+2*m*W S o 1 a.b)/a.b
  k := (W S o 2 (D S a.a)+(p S x+n+2*n)*W S o 1 a.b)/a.b
  L := W S o 3 (W S o 1 a.b)/a.b

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma project {l m n o : K} (pr : Profile S x l m n o)
    {a b : Slice K} (ha : a.Fixed S) (hb : b.Fixed S) (hn : a.b ≠ 0)
    (hs : Solution S x (a.eval x) (b.eval x)) :
    System S x (projected S x l m n o a b) := by
  have h₁ := Coeff.weighted h pr.co 1 ha.cb
  have h₂ := h.dc ha.ca
  have h₃ := h.cp.add pr.cn
  have h₄ : Coeff S 2 := Coeff.num _
  refine ⟨h,pr,rfl,hb.ca.div ha.cb,
    (hb.cb.add (pr.cl.mul h₂)).div ha.cb,(pr.cl.mul h₁).div ha.cb,
    ((h₃.mul h₂).add ((h₄.mul pr.cm).mul h₁)).div ha.cb,
    ((Coeff.weighted h pr.co 2 h₂).add ((h₃.add (h₄.mul pr.cn)).mul h₁)).div ha.cb,
    (Coeff.weighted h pr.co 3 h₁).div ha.cb,?_⟩
  have hi := h.action pr ha hs
  rw [Slice.eval] at hi
  simp only [Table.poly,projected]
  linear_combination (norm := (field_simp; ring)) -hi/a.b

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
