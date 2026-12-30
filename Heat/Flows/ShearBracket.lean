module

public import Heat.Flows.ShearRatio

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

variable {a u : K} (H : Affine S a u)
include H

lemma Affine.bracket (x : K) :
    fibre S (S.R x) = S.R (fibre S x) + rate S a u*fibre S x := by
  have he (w : K) : S.T (param S)*fibre S w = S.T w := by
    change S.T (param S)*((S.T (param S))⁻¹ * S.T w) = _
    rw [← mul_assoc,mul_inv_cancel₀ H.varying,one_mul]
  have hi := congrArg S.R (he x)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hi
  have hb := H.brackets.rt (param S)
  rw [H.rparam,H.value] at hb
  simp only [map_add,Derivation.leibniz,smul_eq_mul,H.basic.tA,d_two,H.base,H.slope] at hb
  apply mul_left_cancel₀ H.varying
  rw [he]
  unfold rate
  linear_combination -hi - H.brackets.rt x + fibre S x*hb + (S.α-S.γ)*(he x)

omit [CharZero K] in
lemma Affine.rates :
    fibre S (drift S a) = 0 ∧ fibre S (rate S a u) = 4*u := by
  simp [drift,rate,Derivation.leibniz,d_two,d_four,H.unit,
    H.fibre_zero.mpr H.basic.tf,H.fibre_zero.mpr H.basic.tA,
    H.fibre_zero.mpr H.base,H.fibre_zero.mpr H.slope]

end Shear
end Moving
end Heat.Flows
