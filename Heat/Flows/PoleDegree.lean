module

public import Heat.Flows.PoleMatrix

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


namespace Proportion

open TranslationODE


namespace Pole
variable {P : Model K} {δ : Derivation ℤ K K}
    {p x y u v k a b c d f g s q w t : K}

variable [CharZero K]

set_option maxHeartbeats 3600000 in
lemma degree (h : Equations P) (hf : P.F ≠ 0)
    (ht : P.T a = 0) (hu : P.T b = 0)
    (ha : P.δ (P.δ a) = 0) (hb : P.δ (P.δ (P.δ b)) = 0)
    (he : P.B₂ a b = 0) : P.δ (P.δ b) = 0 := by
  have hd := slope h ht ha
  have hk := slope₂ h hu hb
  have hw := congrArg (fun x ↦ P.δ (P.δ (P.δ (P.δ x)))) he
  change P.δ (P.δ (P.δ (P.δ (P.B₂ a b)))) = P.δ (P.δ (P.δ (P.δ 0))) at hw
  have hc : P.δ (P.F^3) = 0 := by rw [pow_succ]; simp [Derivation.leibniz,h.flatF]
  unfold Model.B₂ at hw
  have nat (n : ℕ) [n.AtLeastTwo] : P.δ (OfNat.ofNat n : K) = 0 :=
    P.δ.map_natCast n
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,smul_eq_mul,d_sq,h.flatF,hc,nat,
    ha,hb,hd,hk,map_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero] at hw
  have hz : 144*P.F^3*(P.δ (P.δ b))^2 = 0 := by linear_combination -hw
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hf)))

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
