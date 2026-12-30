module

public import Heat.Flows.ShearBalanceTerms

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
namespace System
variable {S : Frame K} {x : K} {P : Table K} [CharZero K] (h : System S x P)
include h

lemma eu : E S (u S x) = P.l*x+2*P.m*x^2+3*P.n*x^3+4*P.o*x^4 := by
  rw [h.velocity]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,h.toHyp.ex,h.toHyp.power_E,
    h.cl.fixed,h.cm.fixed,h.cn.fixed,h.co.fixed]
  push_cast
  ring

lemma du : D S (u S x) =
    D S P.l*x+D S P.m*x^2+D S P.n*x^3+D S P.o*x^4 := by
  rw [h.velocity]
  simp [Derivation.leibniz,h.toHyp.dx,h.toHyp.power_D,mul_comm]

lemma ev : E S (Exceptional.v S x) = -3*P.l*x-4*P.m*x^2+3*(P.d-2*P.n)*x^3 := by
  have h₃ : E S 3 = 0 := (Coeff.num (S := S) 3).fixed
  rw [h.v]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,smul_eq_mul,h.toHyp.ex,
    h.toHyp.power_E,d_two,h₃,h.cl.fixed,h.cm.fixed,h.cn.fixed,h.cd.fixed]
  push_cast
  ring

lemma dv : D S (Exceptional.v S x) =
    -3*D S P.l*x-2*D S P.m*x^2+(D S P.d-2*D S P.n)*x^3 := by
  have h₃ : D S 3 = 0 := by simpa using (D S).map_natCast 3
  rw [h.v]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,smul_eq_mul,h.toHyp.dx,
    h.toHyp.power_D,d_two,h₃]
  ring

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
