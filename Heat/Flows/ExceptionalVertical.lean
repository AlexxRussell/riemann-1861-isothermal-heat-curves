module

public import Heat.Flows.ExceptionalCoefficients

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

lemma gauss :
    G S x = u S x*v S x-(v S x)^2/4-N S x (v S x)/2-J S x := by
  simp only [G,Frame.L,Frame.B,u,v,n,J,Derivation.leibniz,smul_eq_mul,fourth,h.rx,q]
  linear_combination -(x^4*S.h*S.P/2)*h.root

lemma ng : N S x (G S x) = 8*u S x*G S x+x^12*S.R S.L := by
  have he : S.R (x^8) = 8*q S*x^8 := by
    rw [show x^8 = (x^4)^2 by ring,d_sq,fourth,h.rx]
    ring
  rw [n,G,Derivation.leibniz,smul_eq_mul,smul_eq_mul,he,u]
  ring

lemma compatibility :
    N S x (G S x)+(2*v S x-4*u S x)*G S x-N S x (J S x)-
      (v S x-E S (u S x))*J S x = 0 := by
  have he := h.third
  rw [last,Frame.B] at he
  rw [h.ng,h.nj,u,q,v,J,G]
  linear_combination -(x^12/2)*he + (x^8*S.h*(S.R S.P+S.A*S.P)/2)*h.root

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
