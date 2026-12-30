module

public import Heat.Flows.ZeroParameterFluid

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


namespace Vanishing
namespace Profile
variable {P : Model K} {a b d : K}
variable [CharZero K] (p : Profile P a b d) (h : Equations P)
include p h

set_option maxHeartbeats 2400000 in
lemma source_eq : P.U = source P.j a b d (P.D d) (P.D (P.D d)) := by
  have hnat (k : ℕ) [k.AtLeastTwo] : P.R (OfNat.ofNat k : K) = 0 := P.R.map_natCast k
  have he := h.rL
  rw [p.moment_eq h,p.trace h,width p.j p.F,neg_mul,p.line_eq h] at he
  unfold moment at he
  simp only [div_eq_mul_inv,Derivation.leibniz_inv,mul_zero,add_zero,map_neg,map_sub,map_add,Derivation.leibniz,smul_eq_mul,d_sq,cubed,fourth,
    hnat,p.ra h,p.rb h,p.rd,p.rv h,p.rj h,Derivation.map_one_eq_zero] at he
  unfold line at he
  unfold source
  linear_combination -he

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
