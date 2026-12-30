module

public import Heat.Flows.PoleFirst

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

set_option maxHeartbeats 1200000 in
lemma linear (h : Equations P) (hf : P.F ≠ 0) (ht : P.T y = 0)
    (hd : P.δ (P.δ (P.δ y)) = 0) (he : P.B₀ y = 0) : P.δ (P.δ y) = 0 := by
  have hu := slope₂ h ht hd
  have hw := congrArg (fun x ↦ P.δ (P.δ (P.δ x))) he
  have hv : P.δ (4:K) = 0 := d_four _
  change P.δ (P.δ (P.δ (P.B₀ y))) = P.δ (P.δ (P.δ 0)) at hw
  unfold Model.B₀ at hw
  rw [hd,mul_zero,sub_zero] at hw
  have hc : P.δ (P.F^3) = 0 := by rw [pow_succ]; simp [Derivation.leibniz,h.flatF]
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,d_sq,h.flatF,hc,d_two,d_three,
    hv,hd,hu,map_zero,mul_zero,zero_add,add_zero,sub_zero] at hw
  have hz : 12*P.F^2*(P.δ (P.δ y))^2 = 0 := by linear_combination hw
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hf)))

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
