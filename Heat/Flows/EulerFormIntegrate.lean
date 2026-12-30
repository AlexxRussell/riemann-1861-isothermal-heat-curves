module

public import Heat.Flows.EulerFormAntiderivative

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
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma expansion {X Y Z : K} (s : Pencil S x X Y Z) :
    ∃ a b A B c d f g i, Expansion S x a b A B c d f g i := by
  obtain ⟨a,b,ha,hb,hX⟩ := h.line s.X_line
  obtain ⟨j,k,hj,hk,hZ⟩ := h.line s.Z_line
  obtain ⟨l,n,hl,hn,hY⟩ := h.line s.Y_line
  have hi := s.integrated
  have ht : S.T (X^2*u S x) = 0 := by simp [Derivation.leibniz,s.X_line.basic,h.tu]
  have hz := s.nz
  rw [hX,hY,hZ] at hi
  rw [hX] at ht hz
  obtain ⟨c,tc,ec,he⟩ := h.solve ht ha hb hj hk hl hn hi
  have h₂ : Coeff S 2 := ⟨d_two _,d_two _⟩
  have h₃ : Coeff S 3 := by simpa using (Coeff.nat (S := S) 3)
  have h₄ : Coeff S 4 := ⟨d_four _,d_four _⟩
  refine ⟨_,_,_,_,_,_,_,_,_,ha,hb,hz,(ha.mul hj).neg.div h₂,
    ((ha.mul hk).add (hb.mul hj)).neg,tc,?_,(h.cp.mul (ha.pow 2)).neg,
    ((ha.mul hl).add (((h₂.mul h.cp).mul ha).mul hb)).neg.div h₂,
    (((ha.mul hn).add (hb.mul hl)).add (h.cp.mul (hb.pow 2))).neg.div h₃,
    (hb.mul hn).neg.div h₄,?_,?_,?_⟩
  · rw [ec,(hb.mul hk).fixed]
  · intro heq; simp [heq]
  · intro heq
    have he₁ := s.flat (by rw [hX,heq,mul_zero,add_zero,ha.fixed])
    rw [hY,map_add,hl.fixed,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ex,hn.fixed,
      mul_zero,zero_add,zero_add] at he₁
    have he₂ := (mul_eq_zero.mp he₁).resolve_right h.nz
    simp [ec,heq,he₂]
  · unfold primitive at he
    linear_combination he

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
