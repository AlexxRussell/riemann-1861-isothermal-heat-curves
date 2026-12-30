module

public import Heat.Flows.ShearDichotomy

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

def param (S : Frame K) := S.z⁻¹
def fibre (S : Frame K) : Derivation ℤ K K := (S.T (param S))⁻¹ • S.T
def norm (S : Frame K) := param S*S.β^2
def product (S : Frame K) := S.β*S.V
def residual (S : Frame K) := S.z*S.V^2

omit [CharZero K] in
lemma matrix (S : Frame K) (hz : S.z ≠ 0) : product S ^ 2 = norm S * residual S := by
  unfold norm product residual param
  field_simp

variable (H : Data S)
include H

omit [CharZero K] in
lemma Data.param_ne : param S ≠ 0 := inv_ne_zero H.basic.nz

omit [CharZero K] in
lemma Data.varying : S.T (param S) ≠ 0 := by
  rw [param,Derivation.leibniz_inv]
  simp [H.basic.nz,H.basic.varying]

omit [CharZero K] in
lemma Data.fibre_zero {x : K} : fibre S x = 0 ↔ S.T x = 0 := by
  change (S.T (param S))⁻¹ * S.T x = 0 ↔ _
  simp [H.varying]

omit [CharZero K] in
lemma Data.unit : fibre S (param S) = 1 :=
  inv_mul_cancel₀ H.varying

lemma Data.rparam : S.R (param S) = (S.A + 2*S.x) * param S := by
  have hn := H.basic.nz
  rw [param,Derivation.leibniz_inv,smul_eq_mul,H.rz]
  field_simp

omit [CharZero K] in
lemma Data.dparam : S.D (param S) = -2*S.Y*param S := by
  have hn := H.basic.nz
  rw [param,Derivation.leibniz_inv,smul_eq_mul,H.basic.dz]
  field_simp

omit [CharZero K] in
lemma Data.tparam : S.T (param S) = -2*S.V*param S := by
  have hn := H.basic.nz
  rw [param,Derivation.leibniz_inv,smul_eq_mul,H.basic.tz]
  field_simp

omit [CharZero K] in
lemma Data.nonzero : S.V ≠ 0 := by
  intro h
  exact H.basic.varying (by simp [H.basic.tz,h])

end Shear
end Moving
end Heat.Flows
