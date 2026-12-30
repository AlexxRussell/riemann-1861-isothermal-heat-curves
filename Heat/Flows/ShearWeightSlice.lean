module

public import Heat.Flows.ShearWeightCompare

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
structure Slice (K : Type*) where
  a : K
  b : K

def Slice.eval (x : K) (p : Slice K) := p.a+x*p.b

structure Slice.Fixed (S : Frame K) (p : Slice K) : Prop where
  ca : Coeff S p.a
  cb : Coeff S p.b

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma slice {y : K} (hy : Linear S y) : ∃ p : Slice K, p.Fixed S ∧ y = p.eval x := by
  obtain ⟨a,b,ha,hb,he⟩ := h.line hy
  exact ⟨⟨a,b⟩,⟨ha,hb⟩,he⟩

lemma ey {p : Slice K} (hp : p.Fixed S) : E S (p.eval x) = x*p.b := by
  simp [Slice.eval,Derivation.leibniz,h.ex,hp.ca.fixed,hp.cb.fixed,mul_comm]

lemma dy (p : Slice K) : D S (p.eval x) = D S p.a+x*D S p.b := by
  rw [Slice.eval,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dx,mul_zero,add_zero]

lemma ddy (p : Slice K) :
    D S (D S (p.eval x)) = D S (D S p.a)+x*D S (D S p.b) := by
  rw [h.dy,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dx,mul_zero,add_zero]

lemma dey {p : Slice K} (hp : p.Fixed S) : D S (E S (p.eval x)) = x*D S p.b := by
  rw [h.ey hp,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dx,mul_zero,add_zero]

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
