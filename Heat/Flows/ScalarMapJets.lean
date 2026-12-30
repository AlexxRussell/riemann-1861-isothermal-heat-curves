module

public import Heat.Flows.ScalarMapTwist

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


variable {L : Type*} [Field L] {P : Patch K} {W : Space L}

namespace Extension
variable (M : Extension P.P W)
local notation "V" => extendPatch P M

lemma jets {x z : K} (h : Jets P.P P.frame x z) :
    Jets W (V).frame (M.i x) (M.i z) := by
  refine ⟨M.T_zero h.x₀,?_,?_,M.T_zero h.z₀,?_,?_,?_⟩
  · rw [M.lap]
    exact M.T_zero h.x₁
  · rw [M.lap,M.lap]
    exact M.T_zero h.x₂
  · rw [M.lap]
    exact M.T_zero h.z₁
  · rw [M.lap,M.lap]
    exact M.T_zero h.z₂
  change (V).R (M.i x)*(V).D (M.i z) ≠ (V).R (M.i z)*(V).D (M.i x)
  rw [M.R,M.R,M.D,M.D,← map_mul,← map_mul]
  exact M.injective.ne h.independent

end Extension

end Shear
end Moving
end Heat.Flows
