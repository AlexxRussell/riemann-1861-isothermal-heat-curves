module

public import Heat.Flows.EulerOriginSeparate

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
/-- After integrating the determinant identity, the only possible
resonance occurs at degree two. -/
structure Expansion (S : Frame K) (x a b A B c d f g i : K) : Prop where
  ca : Coeff S a
  cb : Coeff S b
  nz : a+x*b ≠ 0
  cA : Coeff S A
  cB : Coeff S B
  tc : S.T c = 0
  dc : E S (E S c) = 0
  cd : Coeff S d
  cf : Coeff S f
  cg : Coeff S g
  ci : Coeff S i
  root : a = 0 → A = 0
  flat : b = 0 → E S c = 0 ∧ g = 0 ∧ i = 0
  form : (a+x*b)^2*u S x = A+B*x+c*x^2+d*x^3+f*x^4+g*x^5+i*x^6

def primitive (x A B d f g i : K) :=
  A+B*x+d*x^3+f*x^4+g*x^5+i*x^6

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma primitive_rule {A B d f g i : K} (hA : Coeff S A) (hB : Coeff S B)
    (hd : Coeff S d) (hf : Coeff S f) (hg : Coeff S g) (hi : Coeff S i) :
    S.T (primitive x A B d f g i) = 0 ∧
    E S (primitive x A B d f g i)-2*primitive x A B d f g i =
      -2*A-B*x+d*x^3+2*f*x^4+3*g*x^5+4*i*x^6 := by
  constructor
  · simp [primitive,Derivation.leibniz,Derivation.leibniz_pow,h.tx,
      hA.basic,hB.basic,hd.basic,hf.basic,hg.basic,hi.basic]
  · simp only [primitive,map_add,Derivation.leibniz,smul_eq_mul,h.ex,h.power_E,
      hA.fixed,hB.fixed,hd.fixed,hf.fixed,hg.fixed,hi.fixed]
    push_cast
    ring

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
