module

public import Heat.Flows.ZeroParameterZero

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

/-- Coefficients on the horizontal line. -/
structure Coefficient (P : Model K) (x : K) : Prop where
  fibre : P.T x = 0
  constant : P.δ x = 0

lemma Coefficient.along (ha : Coefficient P a) (h : Equations P) :
    Coefficient P (P.D a) :=
  ⟨h.tD ha.fibre,by rw [h.commute ha.fibre,ha.constant,map_zero]⟩

lemma expand (h : Equations P) (hy : P.T y = 0) (hu : P.δ (P.δ (P.δ y)) = 0)
    (ht : P.T g = 0) (hg : P.δ g = 2) [CharZero K] :
    ∃ a b d, Coefficient P a ∧ Coefficient P b ∧ Coefficient P d ∧
      y = a*g^2+b*g+d := by
  let a := P.δ (P.δ y)/8
  let b := P.δ y/2-2*a*g
  let d := y-a*g^2-b*g
  have h₈ (δ : Derivation ℤ K K) : δ 8 = 0 := by simpa using δ.map_natCast 8
  have hat : P.T a = 0 := by
    simp [a,Derivation.leibniz_div,h.tδ (h.tδ hy),h₈]
  have had : P.δ a = 0 := by simp [a,Derivation.leibniz_div,hu,h₈]
  have hbt : P.T b = 0 := by
    simp [b,Moving.half,Derivation.leibniz,h.tδ hy,hat,ht,d_two]
  have hbd : P.δ b = 0 := by
    simp only [b,Moving.half,map_sub,Derivation.leibniz,smul_eq_mul,d_two,had,hg]
    unfold a
    ring
  refine ⟨a,b,d,⟨hat,had⟩,⟨hbt,hbd⟩,⟨?_,?_⟩,by unfold d; ring⟩
  · simp [d,Derivation.leibniz,hy,hat,hbt,ht]
  simp only [d,map_sub,Derivation.leibniz,smul_eq_mul,d_sq,hg,had,hbd]
  unfold b
  ring

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
