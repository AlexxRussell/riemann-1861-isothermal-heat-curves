module

public import Heat.Flows.ShearMinimalIntegral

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

namespace Geometry
namespace Minimal
variable {P : Model K} [CharZero K] (h : Minimal P)
include h

lemma condition : 2*P.a*P.z*P.b^2*P.L*P.rate = 0 := by
  have hi := congrArg P.H h.conserved
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.hb',Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,d_sq,h.hL] at hi
  linear_combination -P.L*hi+P.b^2*h.energy_rate-2*P.L*P.w*h.hw+
    (4*P.a*P.L+2*P.a*P.z)*h.conserved

theorem exponent : P.E P.g = 7*P.g := by
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp h.condition).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.an) h.nz)
      (pow_ne_zero 2 h.toLaws.bn)) h.toLaws.ln)

end Minimal

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
