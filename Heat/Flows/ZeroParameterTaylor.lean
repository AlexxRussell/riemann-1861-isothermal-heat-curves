module

public import Heat.Flows.ZeroParameterQuadratic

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
variable {P : Model K} {X Y Z a b c d f g x y z : K}

lemma separate [CharZero K] (h : Equations P) (hi : P.i = P.j) (hf : P.F = 0)
    (ha : P.δ a = 0) (hb : P.δ b = 0) (he : a+P.j⁻¹*b = 0) : a = 0 ∧ b = 0 := by
  have ht := congrArg P.δ he
  rw [map_add,ha,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hb,
    reciprocal h hi hf,map_zero] at ht
  have hz : b = 0 := by linear_combination ht/2
  exact ⟨by simpa [hz] using he,hz⟩

lemma Coefficient.D (ha : Coefficient P a) (h : Equations P) : P.δ (P.D a) = 0 :=
  (ha.along h).constant

lemma Coefficient.DD (ha : Coefficient P a) (h : Equations P) :
    P.δ (P.D (P.D a)) = 0 := (ha.along h).D h

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
