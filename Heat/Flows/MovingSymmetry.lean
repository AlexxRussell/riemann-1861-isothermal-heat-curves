module

public import Heat.Flows.MovingTorsion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {P : Space K} {E : Triad K} {S : Frame K}

namespace Coordinates
variable (h : Coordinates P E S)
include h

lemma rd :
    act S.R E.d ⬝ᵥ E.r = act S.D E.r ⬝ᵥ E.r ∧ act S.R E.d ⬝ᵥ E.d = act S.D E.r ⬝ᵥ E.d := by
  have ht := h.torsion (u := E.r) (v := E.d) (.inl rfl) (.inr (.inl rfl))
  rw [h.R,h.D] at ht
  exact ht

lemma rt :
    act S.R E.t ⬝ᵥ E.r = act S.T E.r ⬝ᵥ E.r ∧ act S.R E.t ⬝ᵥ E.d = act S.T E.r ⬝ᵥ E.d := by
  have ht := h.torsion (u := E.r) (v := E.t) (.inl rfl) (.inr (.inr rfl))
  rw [h.R,h.T] at ht
  exact ht

lemma dt :
    act S.D E.t ⬝ᵥ E.r = act S.T E.d ⬝ᵥ E.r ∧ act S.D E.t ⬝ᵥ E.d = act S.T E.d ⬝ᵥ E.d := by
  have ht := h.torsion (u := E.d) (v := E.t) (.inr (.inl rfl)) (.inr (.inr rfl))
  rw [h.D,h.T] at ht
  exact ht

lemma symm : act S.T E.r ⬝ᵥ E.d = act S.D E.r ⬝ᵥ E.t := by
  rw [skew S.T h.m.rd,← h.dt.1,skew S.D h.m.tr,neg_neg]

variable [CharZero K]

lemma equal_diag (L : Derivation ℤ K K) : act L E.t ⬝ᵥ E.t = act L E.d ⬝ᵥ E.d := by
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  rw [same,same,h.m.tt,h.m.dd]

lemma diag (L : Derivation ℤ K K) (v : K) (hl : L S.z = 2*v*S.z) :
    act L E.d ⬝ᵥ E.d = -v/S.z := by
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  rw [same,h.m.dd,Derivation.leibniz_inv,smul_eq_mul,hl]
  have := h.m.nz
  field_simp

end Coordinates

end Moving
end Heat.Flows
