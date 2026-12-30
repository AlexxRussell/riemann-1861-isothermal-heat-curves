module

public import Heat.Flows.ZeroParameterMoment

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
lemma cubed (δ : Derivation ℤ K K) (x : K) : δ (x^3) = 3*x^2*δ x := by
  rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq]; ring

lemma fourth (δ : Derivation ℤ K K) (x : K) : δ (x^4) = 4*x^3*δ x := by
  rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,cubed]; ring

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
