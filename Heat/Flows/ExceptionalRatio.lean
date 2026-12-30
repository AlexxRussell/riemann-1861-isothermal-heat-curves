module

public import Heat.Flows.ExceptionalLaw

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
def p (S : Frame K) (x : K) := x*(S.A-η S)

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma rm : S.R S.M = (2*S.f+2*η S)*S.M := by
  simp only [h.M,Frame.B,Derivation.leibniz_div,d_four,map_neg,
    Derivation.leibniz,smul_eq_mul,h.ro,h.rate]
  ring

lemma deta : S.D (S.A-η S) = S.h*(S.A-η S)/2 := by
  have he := h.second
  rw [middle,h.rm,h.M,h.rq] at he
  apply mul_left_cancel₀ h.nonnormal
  rw [map_sub]
  linear_combination he

lemma ea : E S (S.A-η S) = -(S.A-η S) := by
  rw [e,h.deta]
  have hn := h.hh
  field_simp

lemma ep : E S (p S x) = 0 := by
  rw [p,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ex,h.ea]
  ring

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
