module

public import Heat.Flows.ShearBalanceCoefficients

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

omit [CharZero K] in
lemma cg₂ : Coeff S (P.g₂) :=
  (((Coeff.num (S := S) 3).neg.mul (h.cl.pow 2)).div (Coeff.num (S := S) 4))

omit [CharZero K] in
lemma cg₃ : Coeff S (P.g₃) :=
  (((h.cl.neg.mul h.cm).div (Coeff.num (S := S) 2)).add h.ct)

omit [CharZero K] in
lemma cg₄ : Coeff S (P.g₄) :=
  (((h.cl.neg.mul h.cn).div (Coeff.num (S := S) 2)).add h.cz)

lemma cg₅ : Coeff S (P.g₅ S) :=
  ((((h.cd.neg.mul h.cm).div (Coeff.num (S := S) 2)).sub h.ci).add ((Coeff.weighted h.toHyp h.co (-1) h.cl).div (Coeff.num (S := S) 2)))

lemma cg₆ : Coeff S (P.g₆) :=
  ((((h.cd.pow 2).neg.div (Coeff.num (S := S) 4)).sub ((h.cd.mul h.cn).div (Coeff.num (S := S) 2))).sub h.cj)

lemma cg₇ : Coeff S (P.g₇ S) :=
  (((Coeff.weighted h.toHyp h.co 1 h.cd).neg.div (Coeff.num (S := S) 2)).sub h.ck)

omit [CharZero K] in
lemma cg₈ : Coeff S (P.g₈) :=
  h.cL.neg

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
