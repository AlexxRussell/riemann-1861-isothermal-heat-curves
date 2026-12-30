module

public import Heat.Flows.RulingScale

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
variable [CharZero K]
variable {S : Frame K} {a u A B Q C : K}

variable (H : Affine S a u) (h : Repeated S u A B Q C)
include H h

omit h in
lemma Affine.radial_residual :
    S.R (residual S) = (-S.A+2*S.x+2*(2*u*param S))*residual S := by
  rw [residual,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,H.rz,H.rv]
  ring

lemma Affine.radial :
    S.R B = (S.A+2*(a+u*B))*B := by
  have ht := translate (H.fibre_zero.mpr h.right) (param S)
  have h₂ := Reg.two (fibre S) (param S-B)
  have hx := (Reg.basic (H.fibre_zero.mpr H.base)).add ((Reg.basic
    (H.fibre_zero.mpr H.slope)).mul ht)
  have ha := Reg.basic (u := param S-B) (H.fibre_zero.mpr H.basic.tA)
  refine advect_scaled H.unit (H.fibre_zero.mpr h.right) (H.fibre_zero.mpr h.zero)
    (L := S.R) (g := -S.A+2*(a+u*B)+2*(2*u*B)) (fun x e => H.fibre_zero.mpr (H.basic.preserveR x (H.fibre_zero.mp e)))
    (H.avoid h.zero) (H.scale_const h).2 (H.scale_const h).1 ?_ ?_ (H.scaled h).2 H.radial_residual
  · rw [H.rparam,H.value]
    exact (ha.add (h₂.mul hx)).mul ht
  · rw [H.value]
    exact (ha.neg.add (h₂.mul hx)).add (h₂.mul ((h₂.mul (.basic (H.fibre_zero.mpr H.slope))).mul ht))

end Shear
end Moving
end Heat.Flows
