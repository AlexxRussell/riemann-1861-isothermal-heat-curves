module

public import Heat.Flows.ShearTransferTerms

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

namespace Extension
variable {L : Type*} [Field L] {P : Patch K} {W : Space L}
  (M : Extension P.P W)
local notation "V" => extendPatch P M

lemma iterate_lap (x : K) (n : ℕ) :
    W.lap^[n] (M.i x) = M.i (P.P.lap^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,M.lap]

lemma iterates {x : K} (ht : ∀ i : ℕ, P.T (P.P.lap^[i] x) = 0) :
    ∀ i : ℕ, (V).frame.T (W.lap^[i] (M.i x)) = 0 := by
  intro i
  rw [M.iterate_lap]
  exact M.T_zero (ht i)

end Extension

end Shear
end Moving
end Heat.Flows
