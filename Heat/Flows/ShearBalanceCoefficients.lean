module

public import Heat.Flows.ShearBalanceCurvature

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
lemma cj₂ : Coeff S (P.j₂) :=
  ((Coeff.num (S := S) 3).neg.mul (h.cl.pow 2))

omit [CharZero K] in
lemma cj₃ : Coeff S (P.j₃) :=
  ((((Coeff.num (S := S) 4).neg.mul h.cl).mul h.cm).sub h.ct)

lemma cj₄ : Coeff S (P.j₄) :=
  ((((h.cd.mul h.cl).sub (((Coeff.num (S := S) 3).mul h.cl).mul h.cn)).sub (h.cm.pow 2)).sub h.cz)

lemma cj₅ : Coeff S (P.j₅ S) :=
  ((((h.cd.mul h.cm).add h.ci).add (Coeff.weighted h.toHyp h.co (-1) h.cl)).sub (h.cm.mul h.cn))

lemma cj₆ : Coeff S (P.j₆ S) :=
  (((h.cd.mul h.cn).add h.cj).add (h.toHyp.dc h.cm))

lemma cj₇ : Coeff S (P.j₇ S) :=
  (h.ck.add (Coeff.weighted h.toHyp h.co 1 h.cn))

omit [CharZero K] in
lemma cj₈ : Coeff S (P.j₈) :=
  h.cL

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
