module

public import Heat.Flows.BalanceExtract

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

lemma number (δ : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    Fraction δ (OfNat.ofNat n : K) := Fraction.basic (δ.map_natCast n)

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable (h : Equations P)
include h

set_option maxHeartbeats 1000000 in
lemma coefficients (ha : Fraction P.δ a) (hb : Fraction P.δ b)
    (hd : Fraction P.δ (P.D a)) (hk : Fraction P.δ (P.D b)) :
    Fraction P.δ (P.B₀ a) ∧ Fraction P.δ (P.B₁ a b) ∧ Fraction P.δ (P.B₂ a b) := by
  have hf := Fraction.basic h.flatF
  have hf₃ : Fraction P.δ (P.F^3) := by rw [pow_succ]; exact hf.sq.mul hf
  unfold Model.B₀ Model.B₁ Model.B₂
  refine ⟨?_,?_,?_⟩
  repeat' first
    | exact ha
    | exact hb
    | exact hd
    | exact hk
    | exact hf
    | exact hf₃
    | apply Fraction.add
    | apply Fraction.sub
    | apply Fraction.mul
    | apply Fraction.neg
    | apply Fraction.sq
    | apply Fraction.derivative
    | apply number

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
