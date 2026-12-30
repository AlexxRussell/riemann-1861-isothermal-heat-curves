module

public import Heat.Flows.ShearRepeated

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

def Proportional (S : Frame K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ S.T c = 0 ∧ S.V = c*param S*S.β

variable {a u : K} (H : Affine S a u)
include H

/-- Complete cubic alternative. The proof uses degree three of
the matrix entries and handles zero coefficients and triple roots. -/
theorem Affine.alternatives :
    Proportional S ∨ ∃ A B Q C, Repeated S u A B Q C ∧ A ≠ Q := by
  rcases Cubic.dichotomy H.derivatives_norm.2 H.derivatives_product H.derivatives_residual
    H.norm_ne (matrix S H.basic.nz) with ⟨c,hc,he⟩|⟨c,l,v,h⟩
  · have ht := H.ratio he
    exact Or.inl ⟨c,fun h₀ => H.nonzero (by rw [ht,h₀,zero_mul,zero_mul]),H.fibre_zero.mp hc,ht⟩
  exact Or.inr (H.repeated h)

end Shear
end Moving
end Heat.Flows
