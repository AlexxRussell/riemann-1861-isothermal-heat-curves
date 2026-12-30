module

public import Heat.Helmholtz.RayCKIff

@[expose] public section

/-! Algebraic rules for quasilinear expressions over a polynomial coordinate ring. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}


variable {r : I → A}

lemma First.of_mem (ha : a ∈ (applyAt s).range) : First s r a := by
  obtain ⟨q,rfl⟩ := ha
  exact .poly _

lemma First.left (h : First s r b) (ha : a ∈ (applyAt s).range) : First s r (a*b) := by
  obtain ⟨q,rfl⟩ := ha
  exact .mul _ h

lemma First.right (h : First s r a) (hb : b ∈ (applyAt s).range) : First s r (a*b) := by
  rw [mul_comm]
  exact h.left hb

lemma First.neg (h : First s r a) : First s r (-a) := by
  have he : -1 ∈ (applyAt s).range := (applyAt s).range.neg_mem (applyAt s).range.one_mem
  simpa using h.left he

lemma First.mem (h : First s r a) (R : Subring A) (hs : ∀ i, s i ∈ R)
    (hr : ∀ i, r i ∈ R) : a ∈ R := by
  have hp (q : Poly I) : applyAt s q ∈ R := by
    induction q using MvPolynomial.induction_on with
    | C j => rw [applyAt_C];exact intCast_mem R j
    | add P Q h k => rw [map_add];exact R.add_mem h k
    | mul_X P j h => rw [map_mul,applyAt_X];exact R.mul_mem h (hs j)
  induction h with
  | poly q => exact hp _
  | axial i => exact hr _
  | add _ _ h k => exact R.add_mem h k
  | mul q _ h => exact R.mul_mem (hp _) h

lemma First.pull {B : Type*} [CommRing B] (φ : B →+* A) {s r : I → B}
    (h : First (φ ∘ s) (φ ∘ r) a) : ∃ b, First s r b ∧ φ b = a := by
  induction h with
  | poly q => exact ⟨_,.poly q,map_applyAt φ s q⟩
  | axial i => exact ⟨_,.axial i,rfl⟩
  | add _ _ h k =>
    obtain ⟨b,hb,rfl⟩ := h
    obtain ⟨c,hc,rfl⟩ := k
    exact ⟨_,hb.add hc,map_add φ _ _⟩
  | mul q _ h =>
    obtain ⟨b,hb,rfl⟩ := h
    exact ⟨_,.mul q hb,by rw [map_mul,map_applyAt]⟩

end Cauchy

end Heat.Helmholtz.Rational
