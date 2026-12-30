module

public import Heat.Flows.ZeroParameterSource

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
lemma variation :
    448*a^2*d+576*a*b^2-720*a*b-168*a*P.D d+216*a-105*P.D (P.D d) = 0 := by
  have hnat (k : ℕ) [k.AtLeastTwo] : P.R (OfNat.ofNat k : K) = 0 := P.R.map_natCast k
  have he := h.force
  rw [p.j,width p.j p.F,p.flux_eq h,p.moment_eq h,p.source_eq h,
    show (4*P.j- -P.j)*P.l = 5*line P.j a b d by rw [← p.line_eq h]; ring] at he
  unfold flux at he
  simp only [div_eq_mul_inv,Derivation.leibniz_inv,mul_zero,add_zero,map_sub,map_add,Derivation.leibniz,smul_eq_mul,d_sq,cubed,fourth,
    hnat,p.ra h,p.rb h,p.rd,p.rv h,p.rj h] at he
  unfold line moment source at he
  apply mul_left_cancel₀ (pow_ne_zero 3 h.nz)
  linear_combination 28*he

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
