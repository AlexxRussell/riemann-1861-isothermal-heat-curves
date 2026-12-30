module

public import Heat.Normal.Pencils
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Coefficientwise real parts of the complex families. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

abbrev bar : ℂ →+* ℂ := starRingEnd ℂ

def realPart (v : Poly) (p : P ℂ) : Prop :=
  MvPolynomial.map Complex.ofRealHom v =
    C (1 / 2 : ℂ) * (p + MvPolynomial.map bar p)

lemma realPart.sound {v : Poly} {p : P ℂ} (h : realPart v p)
    (hp : Admissible (p + MvPolynomial.map bar p)) : Admissible v := by
  apply (admissible_map_iff Complex.ofRealHom Complex.ofReal_injective v).mp
  rw [h]
  exact hp.scale _

lemma map_Q (M : Mat ℂ) : MvPolynomial.map bar (Q M) = Q (M.map bar) := by
  simp [Q, lin]

lemma Two.conjugate {x y p : P ℂ} (h : Two x y p) :
    Two (MvPolynomial.map bar x) (MvPolynomial.map bar y) (MvPolynomial.map bar p) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨MvPolynomial.map bar a, MvPolynomial.map bar b, fun i => by
    simp only [pderiv_map, he, map_add, map_mul]⟩

lemma Chain.conjugate {x y p : P ℂ} (h : Chain x y p) :
    Chain (MvPolynomial.map bar x) (MvPolynomial.map bar y) (MvPolynomial.map bar p) := by
  unfold Chain
  rw [L_map, L_map]
  exact ⟨h.1.conjugate, h.2.1.conjugate, h.2.2.conjugate⟩

lemma Proj.conjugate {M : Mat ℂ} (h : Proj M) : Proj (M.map bar) := by
  refine ⟨fun i j => by simp [h.1 i j], ?_⟩
  ext i j
  have e := congrArg (fun A : Mat ℂ => bar (A i j)) h.2
  simpa [Matrix.mul_apply] using e

theorem complex_projection (M : Mat ℂ) (hM : Proj M) (γ : ℂ) {v : Poly}
    (hv : realPart v (C γ * Q M^3)) : Admissible v := by
  apply hv.sound
  rw [map_mul, map_pow, map_C, map_Q]
  exact projection_pair M (M.map bar) γ (bar γ) hM hM.conjugate

def onto (u : Ix → ℂ) : Mat ℂ := Matrix.of fun i j => u i * u j / (u ⬝ᵥ u)

theorem onto_proj (u : Ix → ℂ) (hu : u ⬝ᵥ u ≠ 0) : Proj (onto u) := by
  refine ⟨fun i j => by simp only [onto, of_apply, mul_comm (u i) (u j)], ?_⟩
  ext i j
  simp only [Matrix.mul_apply, onto, of_apply]
  calc
    _ = (u i * u j / (u ⬝ᵥ u)^2) * (u ⬝ᵥ u) := by
      conv_rhs => rhs; unfold dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      field_simp
    _ = _ := by field_simp

lemma Proj.complement {M : Mat ℂ} (h : Proj M) : Proj (1 - M) := by
  constructor
  · intro i j
    simp [Matrix.one_apply, eq_comm, h.1 i j]
  · rw [sub_mul, one_mul, mul_sub, mul_one, h.2, sub_self, sub_zero]

/-- The two null directions of the restriction of diag(ν) to ν-perp.
A nonzero cross pairing of the two null vectors ensures they are independent
and the restricted form is nondegenerate. -/
structure NullPlane where
  ν : Ix → ℝ
  u : Ix → ℂ
  w : Ix → ℂ
  normal_ne : ν ≠ 0
  in_u : ∑ i, (ν i : ℂ) * u i = 0
  in_w : ∑ i, (ν i : ℂ) * w i = 0
  null_u : ∑ i, (ν i : ℂ) * (u i)^2 = 0
  null_w : ∑ i, (ν i : ℂ) * (w i)^2 = 0
  cross_ne : ∑ i, (ν i : ℂ) * u i * w i ≠ 0
  reality : ((∀ i, bar (u i) = u i) ∧ (∀ i, bar (w i) = w i)) ∨
    (∀ i, bar (u i) = w i)
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  square_u : diagonal u * diagonal u = a • diagonal u + b • diagonal w
  square_w : diagonal w * diagonal w = c • diagonal u + d • diagonal w

def NullPlane.form (D : NullPlane) (γ : ℂ) : P ℂ :=
  C γ * (C D.c * Q (diagonal D.u)^3 - C D.b * Q (diagonal D.w)^3)

lemma diag_sym (u : Ix → ℂ) : Sym (diagonal u) := by
  intro i j
  by_cases h : i = j
  · rw [h]
  · simp [h, Ne.symm h]

lemma conj_diag {u w : Ix → ℂ} (h : ∀ i, bar (u i) = w i) :
    (diagonal u).map bar = diagonal w := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, h]
  · simp [e]

theorem null_plane (D : NullPlane) (γ : ℂ) {v : Poly}
    (hv : realPart v (D.form γ)) : Admissible v := by
  have h : Chain (Q (diagonal D.u)) (Q (diagonal D.w)) (D.form γ) := by
    rw [show D.form γ = C (γ*D.c) * Q (diagonal D.u)^3 +
        C (-(γ*D.b)) * Q (diagonal D.w)^3 by
      simp only [NullPlane.form, map_mul, map_neg]
      ring]
    exact null_cubes _ _ D.a D.b D.c D.d _ _ (diag_sym _) (diag_sym _)
      D.square_u D.square_w (by ring)
  apply hv.sound
  have hc := h.conjugate
  rw [map_Q, map_Q] at hc
  rcases D.reality with ⟨hu,hw⟩ | hu
  · rw [conj_diag hu, conj_diag hw] at hc
    exact (h.add hc).sound
  · have hw (i : Ix) : bar (D.w i) = D.u i := by
      rw [← hu i]
      exact star_star _
    rw [conj_diag hu, conj_diag hw] at hc
    exact (h.add hc.swap).sound

end Heat.Normal
