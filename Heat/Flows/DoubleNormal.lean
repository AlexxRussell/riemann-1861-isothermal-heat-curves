module

public import Heat.Flows.DoubleRepeated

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


open Nonzero
namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

lemma discriminant (hd : disc (M).x (M).L (M).U = 0) : disc a S.L (6*S.M*u) = 0 := by
  change disc (n*a) (n^2*S.L) (6*n^3*S.M*u) = 0 at hd
  apply mul_left_cancel₀ (pow_ne_zero 6 h.nn)
  unfold disc at hd ⊢
  linear_combination hd

omit h [CharZero K] in
lemma u_ne (hu : (M).U ≠ 0) : u ≠ 0 :=
  fun he ↦ hu (show 6*n^3*S.M*u = 0 by rw [he,mul_zero])

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
