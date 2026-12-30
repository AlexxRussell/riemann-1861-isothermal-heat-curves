module

public import Heat.Flows.ShearDerivative

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

namespace Cubic

variable {δ : Derivation ℤ K K}
  {n m b d w x y z p q r s : K}

/-- Taylor coefficients of an element killed by four differentiations. -/
structure Jet (δ : Derivation ℤ K K) (a b c d : K) : Prop where
  one : δ a = b
  two : δ b = 2*c
  three : δ c = 3*d
  four : δ d = 0

lemma jet (h : Cubic δ n) : ∃ a b c, Jet δ n a b c := by
  have h6 : δ (6:K) = 0 := by simpa using δ.map_natCast 6
  refine ⟨δ n,δ (δ n)/2,δ (δ (δ n))/6,rfl,?_,?_,?_⟩
  · ring
  · rw [half]
    ring
  unfold Cubic at h
  simp [Derivation.leibniz_div,h6,h]

end Cubic

end Shear
end Moving
end Heat.Flows
