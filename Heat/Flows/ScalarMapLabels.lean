module

public import Heat.Flows.ScalarMapDirection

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


variable {P : Patch K}

theorem fixed_axis (hr : P.Regular) {y r c : K} (hc : c ≠ 0) (hn : r ≠ 0) :
    P.P.walk (c • axis P.E y r) P.r ≠ 0 ∧ P.P.walk (c • axis P.E y r) P.s ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := hr.coordinates.radial_values (r := P.r) rfl
  obtain ⟨h₄,h₅,h₆⟩ := hr.coordinates.side_values (s := P.s) hr.side
  have he (x : K) : P.P.walk (c • axis P.E y r) x =
      c*(P.P.walk P.E.d x+y*P.P.walk P.E.t x+(-r)*P.P.walk P.E.r x) := by
    rw [axis,walk_smul,walk_add,walk_add,walk_smul,walk_smul]
    rfl
  rw [he,he,h₁,h₂,h₃,h₄,h₅,h₆]
  simp [hc,hn]

end Shear
end Moving
end Heat.Flows
