module

public import Heat.Flows.TranslationODELaplace

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

namespace Frame
variable {P : Frame K}

variable (H : P.Geometry)
include H

lemma Geometry.row (hf : P.T f = 0) (hg : P.T (P.lap f) = 0)
    (hk : P.T (P.lap (P.lap f)) = 0) : Row P.D P.R (P.a^2) P.c P.u P.w f := by
  have h₁ := H.affine hf hg
  have h₂ : P.D (P.D (P.R f)) = 0 := by
    rw [← H.commute,← H.commute,h₁,map_zero]
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [← H.commute,← H.commute,h₂,map_zero]
  rw [← H.evolution hf hg]
  exact H.affine hg hk

/-- The scalar invariants of every translation-adapted nontransnormal
frame with a spanning cyclic witness have precisely two possibilities. -/
theorem Geometry.classify (hf : P.T f = 0) (hg : P.T (P.lap f) = 0)
    (hk : P.T (P.lap (P.lap f)) = 0) (hl : P.T (P.lap (P.lap (P.lap f))) = 0)
    (hi : P.R f*P.D (P.lap f) - P.R (P.lap f)*P.D f ≠ 0) :
    P.c ≠ 0 ∧ ((P.v = 0 ∧ P.w = 0) ∨ (P.v = -P.c ∧ P.u = -P.c ∧ P.w = P.c^2)) := by
  have hh := (H.row hf hg hk).exact_cases (H.row hg hk hl) (H.evolution hf hg) hi
    H.balance H.dc H.w (by rw [d_sq,H.da]; ring) (pow_ne_zero 2 H.positive) H.ru (H.commute _)
  rw [H.du] at hh
  refine ⟨hh.1,?_⟩
  rcases hh.2 with ⟨ha,hb⟩|⟨ha,hb,hc⟩
  · exact Or.inl ⟨by linear_combination ha,hb⟩
  exact Or.inr ⟨eq_neg_of_add_eq_zero_left ha,hb,hc⟩

end Frame

end TranslationODE
end Heat.Flows
