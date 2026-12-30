module

public import Heat.Flows.ShearObstructionSecond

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

namespace Geometry.Obstruction
namespace Flow
variable {s z a w : K} {Δ : Derivation ℤ K K} (h : Flow Δ s z a w)
include h

theorem impossible [CharZero K] (E T : Derivation ℤ K K) (hs : E s = s) (ht : T s = 0)
    (hn : z ≠ 0) (hd : T z ≠ 0) (hl : gap s z ≠ 0)
    (hb : 32*a^2-8*gap s z ≠ 0) (hf : F s z a w = 0) : False := by
  have hi := h.first
  rw [hf,map_zero,mul_zero,zero_add] at hi
  have hp := (mul_eq_zero.mp hi.symm).resolve_left hb
  have hj := h.second
  rw [hp,map_zero] at hj
  exact no_common E T hs ht hn hd hf hp
    ((mul_eq_zero.mp hj.symm).resolve_left (mul_ne_zero (by norm_num) hl))

end Flow

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
