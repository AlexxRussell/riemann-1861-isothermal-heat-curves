module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An interval supplying independent first and second labels

For a pair of components of the spatial gradient, independence at two times
forces an independent pair consisting of the integrated gradient and the
endpoint jump. The functions X, Y are the two primitives. This argument
differentiates the chord identity once in each endpoint.
-/

noncomputable section
namespace Heat

private lemma vanish_deriv {S : Set ℝ} (ho : IsOpen S) {p d : ℝ}
    (hp : p ∈ S) {f : ℝ → ℝ} (hd : HasDerivAt f d p)
    (hz : ∀ s ∈ S, f s = 0) : d = 0 := by
  have he : HasDerivAt (fun _ : ℝ => (0 : ℝ)) d p :=
    hd.congr_of_eventuallyEq (Filter.eventually_of_mem (ho.mem_nhds hp)
      (fun s hs => (hz s hs).symm))
  exact he.unique (hasDerivAt_const p (0 : ℝ))

private lemma decay_unique {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S)
    {g : ℝ → ℝ} {k p q : ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hd : ∀ t ∈ S, HasDerivAt g (k * g t) t) (h0 : g p = 0) : g q = 0 := by
  let F : ℝ → ℝ := fun t => Real.exp (-k * t) * g t
  have hdF : ∀ t ∈ S, HasDerivAt F 0 t := by
    intro t ht
    have e := (((hasDerivAt_id' t).const_mul (-k)).exp).mul (hd t ht)
    have h : HasDerivAt F (Real.exp (-k * t) * (-k * 1) * g t +
        Real.exp (-k * t) * (k * g t)) t := e
    rw [show Real.exp (-k * t) * (-k * 1) * g t +
        Real.exp (-k * t) * (k * g t) = 0 by ring] at h
    exact h
  have h := ho.is_const_of_deriv_eq_zero hc
    (show DifferentiableOn ℝ F S from fun t ht =>
      (hdF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hdF t ht).deriv) hq hp
  change Real.exp (-k * q) * g q = Real.exp (-k * p) * g p at h
  rw [h0, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)

private lemma collinear_factor {a b u v : ℝ} (h : a * v = b * u)
    (hn : a ≠ 0 ∨ b ≠ 0) : ∃ k : ℝ, u = k * a ∧ v = k * b := by
  rcases hn with ha | hb
  · refine ⟨u / a, (div_mul_cancel₀ u ha).symm, ?_⟩
    apply mul_left_cancel₀ ha
    calc
      a * v = b * u := h
      _ = a * (u / a * b) := by
        rw [← mul_assoc, mul_div_cancel₀ _ ha, mul_comm]
  · refine ⟨v / b, ?_, (div_mul_cancel₀ v hb).symm⟩
    apply mul_left_cancel₀ hb
    calc
      b * u = a * v := h.symm
      _ = b * (v / b * a) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hb, mul_comm]

theorem chord {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S)
    (X Y x y dx dy : ℝ → ℝ)
    (hX : ∀ s ∈ S, HasDerivAt X (x s) s) (hY : ∀ s ∈ S, HasDerivAt Y (y s) s)
    (hx : ∀ s ∈ S, HasDerivAt x (dx s) s) (hy : ∀ s ∈ S, HasDerivAt y (dy s) s)
    {p q : ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hdet : x p * y q - y p * x q ≠ 0) :
    ∃ s ∈ S, ∃ t ∈ S, (X s - X t) * (y s - y t) - (Y s - Y t) * (x s - x t) ≠ 0 := by
  by_contra no
  have h1 : ∀ s ∈ S, ∀ t ∈ S,
      (x s * (y s - y t) + (X s - X t) * dy s) -
      (y s * (x s - x t) + (Y s - Y t) * dx s) = 0 := by
    intro s hs t ht
    exact vanish_deriv ho hs
      ((((hX s hs).sub_const (X t)).mul ((hy s hs).sub_const (y t))).sub
       (((hY s hs).sub_const (Y t)).mul ((hx s hs).sub_const (x t))))
      (fun r hr => by
        by_contra hn
        exact no ⟨r, hr, t, ht, hn⟩)
  have h2 : ∀ t ∈ S, x p * dy t + x t * dy p - y p * dx t - y t * dx p = 0 := by
    intro t ht
    have e := vanish_deriv ho ht
      (((((hy t ht).const_sub (y p)).const_mul (x p)).add
        (((hX t ht).const_sub (X p)).mul_const (dy p))).sub
       ((((hx t ht).const_sub (x p)).const_mul (y p)).add
        (((hY t ht).const_sub (Y p)).mul_const (dx p))))
      (h1 p hp)
    linarith only [e]
  have hne : x p ≠ 0 ∨ y p ≠ 0 := by
    by_cases h : x p = 0
    · right
      intro h'
      exact hdet (by rw [h, h']; ring)
    · exact Or.inl h
  obtain ⟨k, hkx, hky⟩ := collinear_factor
    (show x p * dy p = y p * dx p by linarith only [h2 p hp]) hne
  apply hdet
  refine decay_unique (g := fun t => x p * y t - y p * x t) (k := k)
    ho hc hp hq ?_ (by ring)
  intro t ht
  have e := h2 t ht
  rw [hkx, hky] at e
  have hv : k * (x p * y t - y p * x t) = x p * dy t - y p * dx t := by
    linarith only [e]
  change HasDerivAt _ (k * (x p * y t - y p * x t)) t
  rw [hv]
  exact ((hy t ht).const_mul (x p)).sub ((hx t ht).const_mul (y p))

end Heat
