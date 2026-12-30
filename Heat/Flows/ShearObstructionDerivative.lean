module

public import Heat.Flows.ShearObstructionData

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

omit h in
lemma pow3 (δ : Derivation ℤ K K) (x : K) : δ (x^3) = 3*x^2*δ x := by
  rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq]
  ring

omit h in
lemma pow4 (δ : Derivation ℤ K K) (x : K) : δ (x^4) = 4*x^3*δ x := by
  rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,pow3]
  ring

omit h in
lemma pow5 (δ : Derivation ℤ K K) (x : K) : δ (x^5) = 5*x^4*δ x := by
  rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,pow4]
  ring

omit h in
lemma pow6 (δ : Derivation ℤ K K) (x : K) : δ (x^6) = 6*x^5*δ x := by
  rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,pow5]
  ring

end Flow

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
