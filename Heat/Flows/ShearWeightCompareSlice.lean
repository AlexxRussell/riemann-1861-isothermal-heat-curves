module

public import Heat.Flows.ShearWeightPotential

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

lemma step {a b : Slice K} (ha : a.Fixed S) (hb : b.Fixed S)
    (hs : Solution S x (a.eval x) (b.eval x)) : Step S P a b := by
  have h₁ := Coeff.weighted h.toHyp h.co 1 ha.cb
  have h₂ := h.toHyp.dc ha.ca
  have h₃ : Coeff S 2 := Coeff.num _
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := h.toHyp.compare5
    (hb.ca.sub (h.ct.mul ha.cb)) (hb.cb.sub ((h.cz.mul ha.cb).sub (h.cl.mul h₂)))
    ((h.ci.mul ha.cb).sub (h.cl.mul h₁))
    ((h.cj.mul ha.cb).sub ((h.cd.mul h₂).add ((h₃.mul h.cm).mul h₁)))
    ((h.ck.mul ha.cb).sub ((Coeff.weighted h.toHyp h.co 2 h₂).add
      ((h.cd.add (h₃.mul h.cn)).mul h₁)))
    ((h.cL.mul ha.cb).sub (Coeff.weighted h.toHyp h.co 3 h₁)) (h.action ha hs)
  exact ⟨ha,hb,sub_eq_zero.mp e₀,sub_eq_zero.mp e₁,sub_eq_zero.mp e₂,
    sub_eq_zero.mp e₃,sub_eq_zero.mp e₄,sub_eq_zero.mp e₅⟩

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
