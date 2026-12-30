module

public import Heat.Flows.ShearParameter
public import Heat.Flows.MovingConnection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

/-- Orthogonal scaled frame with nonzero transverse derivative of
the normal speed and affine shear in the varying parameter. -/
structure Affine (S : Frame K) (a u : K) : Prop extends Data S where
  nonnormal : S.B ≠ 0
  brackets : Brackets S
  base : S.T a = 0
  slope : S.T u = 0
  value : S.x = a+u*param S

variable {a u : K} (H : Affine S a u)
include H

omit [CharZero K] in
lemma Affine.beta_ne : S.β ≠ 0 := by
  intro hz
  have he := H.curvature.rb
  rw [hz,map_zero,mul_zero,zero_sub] at he
  exact mul_ne_zero (mul_ne_zero H.nonnormal H.basic.nz) H.nonzero (neg_eq_zero.mp he.symm)

omit [CharZero K] in
lemma Affine.norm_ne : norm S ≠ 0 :=
  mul_ne_zero H.param_ne (pow_ne_zero _ H.beta_ne)

omit [CharZero K] in
lemma Affine.tx : S.T S.x = -2*u*param S*S.V := by
  rw [H.value,map_add,Derivation.leibniz,smul_eq_mul,H.base,H.slope,
    smul_zero,add_zero,zero_add,H.tparam]
  ring

lemma Affine.rv : S.R S.V = 2*(S.x+u*param S)*S.V := by
  have he := H.brackets.rt S.z
  rw [H.basic.tz,H.rz,Frame.α,Frame.γ,H.w] at he
  simp only [map_neg,map_add,Derivation.leibniz,smul_eq_mul,H.basic.tA,d_two,
    H.rz,H.basic.tz,H.tx] at he
  apply mul_left_cancel₀ H.basic.nz
  linear_combination he/2

lemma Affine.rw :
    S.B*residual S = (S.f-S.A+4*a+6*u*param S)*product S-S.R (product S) := by
  unfold residual product
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,H.rb,H.rv,H.value]
  ring

end Shear
end Moving
end Heat.Flows
