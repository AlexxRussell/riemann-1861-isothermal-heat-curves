module

public import Heat.Flows.ZeroParameterConclusion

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

/-- The real-field property used by the classification. The last three
terms account for the squared speed of the second label. -/
def FiveSquares (K : Type*) [Field K] : Prop :=
  ∀ a b c d e : K, a^2+b^2+c^2+d^2+e^2 = 0 → a = 0

namespace FiveSquares

variable (h : FiveSquares K)
include h

lemma anisotropic : Anisotropic K := by
  intro v hv
  rw [dotProduct,Fin.sum_univ_three] at hv
  ext i
  change v i = 0
  fin_cases i
  · exact h (v 0) (v 1) (v 2) 0 0 (by linear_combination hv)
  · exact h (v 1) (v 0) (v 2) 0 0 (by linear_combination hv)
  exact h (v 2) (v 0) (v 1) 0 0 (by linear_combination hv)

lemma speed (v : Vec K) {a b t : K} (he : a^2+b^2+t^2*(v ⬝ᵥ v) = 0) : a = 0 := by
  rw [dotProduct,Fin.sum_univ_three] at he
  exact h a b (t*v 0) (t*v 1) (t*v 2) (by linear_combination he)

end FiveSquares

end Proportion
end Shear
end Moving
end Heat.Flows
