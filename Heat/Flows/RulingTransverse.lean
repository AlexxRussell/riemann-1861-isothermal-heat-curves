module

public import Heat.Flows.RulingRadial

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

def cross (S : Frame K) (a u t : K) := y₀ S+t*(y₁ S a+t*y₂ S a u)

variable (H : Affine S a u) (h : Repeated S u A B Q C)
include H h

omit h in
lemma Affine.dv :
    S.D S.V = -(S.F+2*param S*(y₁ S a+2*param S*y₂ S a u))*S.V := by
  have ht : S.T S.Y = -2*S.V*param S*(y₁ S a+2*param S*y₂ S a u) := by
    obtain ⟨h₀,h₁,h₂⟩ := H.y_basic
    rw [H.y]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,H.tparam,h₀,h₁,h₂]
    ring
  have he := H.brackets.dt S.z
  simp only [H.basic.tz,H.basic.dz,Derivation.leibniz,smul_eq_mul,d_two,ht] at he
  apply mul_left_cancel₀ H.basic.nz
  linear_combination he/2

omit h in
lemma Affine.transverse_residual :
    S.D (residual S) =
      (2*S.Y-2*(S.F+2*param S*(y₁ S a+2*param S*y₂ S a u)))*residual S := by
  rw [residual,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,H.basic.dz,H.dv]
  ring

lemma Affine.transverse : S.D B = -2*cross S a u B*B := by
  have ht := translate (H.fibre_zero.mpr h.right) (param S)
  have h₂ := Reg.two (fibre S) (param S-B)
  obtain ⟨h₀,h₁,h₃⟩ := H.y_basic
  have hy : Reg (fibre S) (param S-B) S.Y (cross S a u B) := by
    rw [H.y]
    exact (Reg.basic (H.fibre_zero.mpr h₀)).add (ht.mul ((Reg.basic
      (H.fibre_zero.mpr h₁)).add (ht.mul (.basic (H.fibre_zero.mpr h₃)))))
  have hf : Reg (fibre S) (param S-B) S.F (S.P*B+S.Q) := by
    rw [Frame.F,div_eq_mul_inv]
    exact ((Reg.basic (H.fibre_zero.mpr H.basic.tP)).mul ht).add (.basic (H.fibre_zero.mpr H.basic.tQ))
  refine advect_scaled H.unit (H.fibre_zero.mpr h.right) (H.fibre_zero.mpr h.zero)
    (L := S.D) (g := 2*cross S a u B-2*(S.P*B+S.Q+2*B*(y₁ S a+2*B*y₂ S a u))) (fun x e => H.fibre_zero.mpr (H.basic.preserveD x (H.fibre_zero.mp e)))
    (H.avoid h.zero) (H.scale_const h).2 (H.scale_const h).1 ?_ ?_ (H.scaled h).2 H.transverse_residual
  · rw [H.dparam]
    exact (h₂.neg.mul hy).mul ht
  · exact (h₂.mul hy).sub (h₂.mul (hf.add ((h₂.mul ht).mul
      ((Reg.basic (H.fibre_zero.mpr h₁)).add ((h₂.mul ht).mul (.basic (H.fibre_zero.mpr h₃)))))))

end Shear
end Moving
end Heat.Flows
