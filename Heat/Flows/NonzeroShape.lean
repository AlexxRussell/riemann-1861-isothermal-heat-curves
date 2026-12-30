module

public import Heat.Flows.NonzeroJunction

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


namespace Nonzero
variable {P : Model K} {a b : K}

/-- When the logistic parameter is nonzero, both admissible slopes
force a repeated root. -/
theorem classification [CharZero K] (h : Equations P) (hi : P.i = P.j) (hf : P.F ≠ 0) :
    P.U ≠ 0 ∧ disc P.x P.L P.U = 0 := by
  obtain ⟨a,b,ha,hb,hl,h₀,h₁,h₂⟩ := Pole.reduce h hi hf
  have u : Pair P a b := ⟨h,hi,hf,ha,hb,hl,h₀,h₁,h₂⟩
  rcases u.choice with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact u.flat_result hu hv
  exact u.rising_result hu hv

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
