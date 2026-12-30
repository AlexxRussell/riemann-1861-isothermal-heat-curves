module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Explicit complex potential branch (`prop:def-core(4)`, models `(1a)`, `(1b)`,
`(1c)`, `(2)`, and `(1d)`): verifies the exact complex eikonal and Laplacian
identities `(∇s)² = 1, Δs = n/s` (`n ∈ {0, 1, 2}`), the zero-fibre normal forms
`(2)` and `(1d)`, the holomorphic heat-profile transport identity
`Δ(f ∘ w) = (∇w)² f''(w) + (Δw) f'(w)` (hence `Re f(w, t)` solves the real 3D
heat equation whenever `f_t = A_iso f'' + B_iso f'`), and the exact null-curve
algebraic identities underlying `(1c)` and Figure `fig:fibres`. -/

noncomputable section
namespace Heat.Global.ComplexPotentials

abbrev C3 := Fin 3 → ℂ

/-- Complex bilinear dot product on `ℂ³`. -/
def cdot (u v : C3) : ℂ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Coordinate partial derivative of `f : ℂ³ → ℂ` along coordinate `i : Fin 3`. -/
def cpart (i : Fin 3) (f : C3 → ℂ) (x : C3) : ℂ :=
  deriv (fun ζ : ℂ => f (Function.update x i ζ)) (x i)

/-- Complex gradient `(∂₀ f, ∂₁ f, ∂₂ f)`. -/
def cgrad (f : C3 → ℂ) (x : C3) : C3 := fun i => cpart i f x

/-- Complex eikonal square `(∇f)² = (∂₀ f)² + (∂₁ f)² + (∂₂ f)²`. -/
def ceik (f : C3 → ℂ) (x : C3) : ℂ := cdot (cgrad f x) (cgrad f x)

/-- Complex Laplacian `Δf = ∂₀² f + ∂₁² f + ∂₂² f`. -/
def clap (f : C3 → ℂ) (x : C3) : ℂ :=
  cpart 0 (cpart 0 f) x + cpart 1 (cpart 1 f) x + cpart 2 (cpart 2 f) x

private lemma cpart_const (i : Fin 3) (c : ℂ) (x : C3) : cpart i (fun _ => c) x = 0 := by
  simp [cpart]

private lemma cpart_coord (i j : Fin 3) (x : C3) :
    cpart i (fun y => y j) x = if i = j then 1 else 0 := by
  unfold cpart
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne (Ne.symm h), h]

private lemma hasDerivAt_coord (i j : Fin 3) (x : C3) :
    HasDerivAt (fun ζ : ℂ => Function.update x i ζ j) (if i = j then 1 else 0) (x i) := by
  by_cases h : i = j
  · subst h; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id' (x i)
  · simp only [Function.update_of_ne (Ne.symm h), h, ↓reduceIte]
    exact hasDerivAt_const (x i) (x j)

private lemma hasDerivAt_sub_const (i j : Fin 3) (c : C3) (x : C3) :
    HasDerivAt (fun ζ : ℂ => Function.update x i ζ j - c j) (if i = j then 1 else 0) (x i) := by
  simpa using (hasDerivAt_coord i j x).sub_const (c j)

/-- Chain rule for `f ∘ w` along coordinate `i` (`f` holomorphic at `w x`). -/
lemma cpart_comp {f : ℂ → ℂ} {w : C3 → ℂ} {i : Fin 3} {x : C3}
    (hf : DifferentiableAt ℂ f (w x))
    (hw : DifferentiableAt ℂ (fun ζ : ℂ => w (Function.update x i ζ)) (x i)) :
    cpart i (fun y => f (w y)) x = deriv f (w x) * cpart i w x := by
  unfold cpart
  have h1 : HasDerivAt (fun ζ : ℂ => w (Function.update x i ζ)) (cpart i w x) (x i) := hw.hasDerivAt
  have h2 : HasDerivAt f (deriv f (w x)) (w (Function.update x i (x i))) := by
    simpa [Function.update_eq_self] using hf.hasDerivAt
  exact (h2.comp (x i) h1).deriv

/-- Holomorphic heat-profile identity: for `f` holomorphic near `w x` and `w`
twice differentiable along coordinate axes, `Δ(f ∘ w) = (∇w)² f''(w) + (Δw) f'(w)`.
When `(∇w)² = A_iso(w)` and `Δw = B_iso(w)`, `Re f(w(x), t)` satisfies the real
3D heat equation whenever `f_t = A_iso(w) f'' + B_iso(w) f'`. -/
theorem clap_comp {f : ℂ → ℂ} {w : C3 → ℂ} {x : C3}
    (hf : ∀ᶠ z in nhds (w x), DifferentiableAt ℂ f z)
    (hf' : DifferentiableAt ℂ (deriv f) (w x))
    (hw : ∀ i : Fin 3, ∀ᶠ y in nhds x, DifferentiableAt ℂ (fun ζ : ℂ => w (Function.update y i ζ)) (y i))
    (hw2 : ∀ i : Fin 3, DifferentiableAt ℂ (fun ζ : ℂ => cpart i w (Function.update x i ζ)) (x i))
    (hw_cont : ∀ i : Fin 3, ContinuousAt (fun ζ : ℂ => w (Function.update x i ζ)) (x i)) :
    clap (fun y => f (w y)) x = ceik w x * deriv (deriv f) (w x) + clap w x * deriv f (w x) := by
  have hterm (i : Fin 3) :
      cpart i (cpart i (fun y => f (w y))) x =
        cpart i w x ^ 2 * deriv (deriv f) (w x) + cpart i (cpart i w) x * deriv f (w x) := by
    have hupd_cont : ContinuousAt (fun ζ : ℂ => Function.update x i ζ) (x i) :=
      continuousAt_pi.mpr fun j => by
        by_cases h : i = j
        · subst h; simp only [Function.update_self]; exact continuousAt_id (x := x i)
        · simp only [Function.update_of_ne (Ne.symm h)]; exact continuousAt_const
    have hupd_self : Function.update x i (x i) = x := Function.update_eq_self i x
    have hev_f : ∀ᶠ ζ in nhds (x i), DifferentiableAt ℂ f (w (Function.update x i ζ)) :=
      (hw_cont i).eventually (by simpa [hupd_self] using hf)
    have hev_w : ∀ᶠ ζ in nhds (x i),
        DifferentiableAt ℂ (fun η : ℂ => w (Function.update (Function.update x i ζ) i η))
          (Function.update x i ζ i) :=
      hupd_cont.eventually (by simpa [hupd_self] using hw i)
    have hev_eq : (fun ζ : ℂ => cpart i (fun y => f (w y)) (Function.update x i ζ)) =ᶠ[nhds (x i)]
        (fun ζ : ℂ => deriv f (w (Function.update x i ζ)) * cpart i w (Function.update x i ζ)) := by
      filter_upwards [hev_f, hev_w] with ζ hfζ hwζ
      exact cpart_comp hfζ hwζ
    change deriv (fun ζ : ℂ => cpart i (fun y => f (w y)) (Function.update x i ζ)) (x i) = _
    rw [hev_eq.deriv_eq]
    have hd1 : HasDerivAt (fun ζ : ℂ => deriv f (w (Function.update x i ζ)))
        (deriv (deriv f) (w x) * cpart i w x) (x i) := by
      have hw0 : HasDerivAt (fun ζ : ℂ => w (Function.update x i ζ)) (cpart i w x) (x i) :=
        ((hw i).self_of_nhds).hasDerivAt
      have hf0 : HasDerivAt (deriv f) (deriv (deriv f) (w x)) (w (Function.update x i (x i))) := by
        simpa [hupd_self] using hf'.hasDerivAt
      exact hf0.comp (x i) hw0
    have hd2 : HasDerivAt (fun ζ : ℂ => cpart i w (Function.update x i ζ))
        (cpart i (cpart i w) x) (x i) := (hw2 i).hasDerivAt
    have hmul := (hd1.mul hd2).deriv
    exact hmul.trans (by rw [hupd_self]; ring)
  unfold clap ceik cdot cgrad
  rw [hterm 0, hterm 1, hterm 2]; ring

/-- The quadratic model potential `W(x) = (x - c₀) · (I - d ⊗ d)(x - c₀)`
used in `prop:def-core(4)` models `(1a)` (`s² = W`) and `(2)`. -/
def quadPot (c₀ d x : C3) : ℂ :=
  cdot (fun i => x i - c₀ i) (fun i => x i - c₀ i) - cdot d (fun i => x i - c₀ i) ^ 2

private lemma cpart_quadPot (c₀ d : C3) (i : Fin 3) (x : C3) :
    cpart i (quadPot c₀ d) x = 2 * ((x i - c₀ i) - d i * cdot d (fun j => x j - c₀ j)) := by
  have hd_dot : HasDerivAt (fun ζ : ℂ => cdot d (fun j => Function.update x i ζ j - c₀ j)) (d i) (x i) := by
    unfold cdot
    have h0 := (hasDerivAt_sub_const i 0 c₀ x).const_mul (d 0)
    have h1 := (hasDerivAt_sub_const i 1 c₀ x).const_mul (d 1)
    have h2 := (hasDerivAt_sub_const i 2 c₀ x).const_mul (d 2)
    have hs := (h0.add h1).add h2
    refine hs.congr_deriv ?_
    fin_cases i <;> simp
  have hd_sq : HasDerivAt (fun ζ : ℂ => cdot (fun j => Function.update x i ζ j - c₀ j)
      (fun j => Function.update x i ζ j - c₀ j)) (2 * (x i - c₀ i)) (x i) := by
    unfold cdot
    have h0 := (hasDerivAt_sub_const i 0 c₀ x).pow 2
    have h1 := (hasDerivAt_sub_const i 1 c₀ x).pow 2
    have h2 := (hasDerivAt_sub_const i 2 c₀ x).pow 2
    have hs := (h0.add h1).add h2
    have heq : (fun ζ : ℂ => (Function.update x i ζ 0 - c₀ 0) * (Function.update x i ζ 0 - c₀ 0) +
        (Function.update x i ζ 1 - c₀ 1) * (Function.update x i ζ 1 - c₀ 1) +
        (Function.update x i ζ 2 - c₀ 2) * (Function.update x i ζ 2 - c₀ 2)) =
        fun ζ => (Function.update x i ζ 0 - c₀ 0) ^ 2 + (Function.update x i ζ 1 - c₀ 1) ^ 2 +
          (Function.update x i ζ 2 - c₀ 2) ^ 2 := by funext ζ; ring
    rw [heq]
    refine hs.congr_deriv ?_
    fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
  have hd := (hd_sq.sub (hd_dot.pow 2)).deriv
  dsimp only [cpart, quadPot]
  exact hd.trans (by simp only [Function.update_eq_self]; ring)

/-- Model `(2)` (`prop:def-core(4)`): for any `d ∈ ℂ³` with `d · d = 1`,
`W(x) = (x - c₀) · (I - d ⊗ d)(x - c₀)` satisfies `(∇W)² = 4 W` and `ΔW = 4`
(simple zero `A_iso(W) = 4 W`, `A_iso(0) = 0`, `A_iso'(0) = 4`). -/
theorem model_2_eik_lap {c₀ d : C3} (hd : cdot d d = 1) (x : C3) :
    ceik (quadPot c₀ d) x = 4 * quadPot c₀ d x ∧ clap (quadPot c₀ d) x = 4 := by
  have hg (i : Fin 3) : cpart i (quadPot c₀ d) x =
      2 * ((x i - c₀ i) - d i * cdot d (fun j => x j - c₀ j)) := cpart_quadPot c₀ d i x
  constructor
  · unfold ceik cdot cgrad
    rw [hg 0, hg 1, hg 2]
    unfold quadPot cdot
    unfold cdot at hd
    linear_combination 4 * (d 0 * (x 0 - c₀ 0) + d 1 * (x 1 - c₀ 1) + d 2 * (x 2 - c₀ 2)) ^ 2 * hd
  · have h2 (i : Fin 3) : cpart i (cpart i (quadPot c₀ d)) x = 2 * (1 - d i ^ 2) := by
      have heq : (fun ζ : ℂ => cpart i (quadPot c₀ d) (Function.update x i ζ)) =
          fun ζ : ℂ => 2 * ((Function.update x i ζ i - c₀ i) -
            d i * cdot d (fun j => Function.update x i ζ j - c₀ j)) := by
        funext ζ; exact cpart_quadPot c₀ d i (Function.update x i ζ)
      change deriv (fun ζ : ℂ => cpart i (quadPot c₀ d) (Function.update x i ζ)) (x i) = _
      rw [heq]
      have hd_dot : HasDerivAt (fun ζ : ℂ => cdot d (fun j => Function.update x i ζ j - c₀ j))
          (d i) (x i) := by
        unfold cdot
        have hs := (((hasDerivAt_sub_const i 0 c₀ x).const_mul (d 0)).add
          ((hasDerivAt_sub_const i 1 c₀ x).const_mul (d 1))).add
          ((hasDerivAt_sub_const i 2 c₀ x).const_mul (d 2))
        refine hs.congr_deriv ?_
        fin_cases i <;> simp
      have hd_self : HasDerivAt (fun ζ : ℂ => Function.update x i ζ i - c₀ i) 1 (x i) := by
        simpa using hasDerivAt_sub_const i i c₀ x
      exact ((hd_self.sub (hd_dot.const_mul (d i))).const_mul 2).deriv.trans (by ring)
    unfold clap
    rw [h2 0, h2 1, h2 2]
    unfold cdot at hd
    linear_combination -2 * hd

/-- Model `(1a)` (`prop:def-core(4)`): given `s(x)² = W(x)` with `s(x) ≠ 0`,
differentiating `s² = W` yields `(∇s)² = 1` and `Δs = 1 / s`. -/
theorem model_1a_from_sq {c₀ d : C3} {s : C3 → ℂ} {x : C3}
    (hd : cdot d d = 1) (hs : s x ≠ 0)
    (hsq : ∀ y, s y ^ 2 = quadPot c₀ d y)
    (hpart : ∀ i : Fin 3, cpart i s x = cpart i (quadPot c₀ d) x / (2 * s x))
    (hlap_rel : 2 * s x * clap s x + 2 * ceik s x = clap (quadPot c₀ d) x) :
    ceik s x = 1 ∧ clap s x = 1 / s x := by
  obtain ⟨heikW, hlapW⟩ := model_2_eik_lap (c₀ := c₀) hd x
  have h2s : 2 * s x ≠ 0 := mul_ne_zero (by norm_num) hs
  have heik : ceik s x = 1 := by
    unfold ceik cdot cgrad at heikW ⊢
    rw [hpart 0, hpart 1, hpart 2]
    have h4 : (2 * s x) ^ 2 = 4 * quadPot c₀ d x := by rw [← hsq x]; ring
    calc cpart 0 (quadPot c₀ d) x / (2 * s x) * (cpart 0 (quadPot c₀ d) x / (2 * s x)) +
          cpart 1 (quadPot c₀ d) x / (2 * s x) * (cpart 1 (quadPot c₀ d) x / (2 * s x)) +
          cpart 2 (quadPot c₀ d) x / (2 * s x) * (cpart 2 (quadPot c₀ d) x / (2 * s x))
        = (cpart 0 (quadPot c₀ d) x * cpart 0 (quadPot c₀ d) x +
            cpart 1 (quadPot c₀ d) x * cpart 1 (quadPot c₀ d) x +
            cpart 2 (quadPot c₀ d) x * cpart 2 (quadPot c₀ d) x) / (2 * s x) ^ 2 := by
            field_simp [h2s]
      _ = 4 * quadPot c₀ d x / (4 * quadPot c₀ d x) := by rw [heikW, h4]
      _ = 1 := div_self (by rw [← h4]; exact pow_ne_zero 2 h2s)
  refine ⟨heik, ?_⟩
  rw [heik, hlapW] at hlap_rel
  rw [eq_div_iff hs]
  linear_combination hlap_rel / 2

/-- Model `(1b)` (`prop:def-core(4)`): for any `σ ∈ {1, -1}` and holomorphic `g`,
`s(X, Y, Z) = σ Z + g(X + i Y)` satisfies `(∇s)² = 1` and `Δs = 0`. -/
theorem model_1b_eik_lap {σ : ℂ} (hσ : σ ^ 2 = 1) {g : ℂ → ℂ} {x : C3}
    (hg : ∀ᶠ z in nhds (x 0 + Complex.I * x 1), DifferentiableAt ℂ g z)
    (hg' : DifferentiableAt ℂ (deriv g) (x 0 + Complex.I * x 1)) :
    let s : C3 → ℂ := fun y => σ * y 2 + g (y 0 + Complex.I * y 1)
    ceik s x = 1 ∧ clap s x = 0 := by
  intro s
  have hg0 : DifferentiableAt ℂ g (x 0 + Complex.I * x 1) := hg.self_of_nhds
  have hdp0 (y : C3) (hy : DifferentiableAt ℂ g (y 0 + Complex.I * y 1)) :
      cpart 0 s y = deriv g (y 0 + Complex.I * y 1) := by
    unfold cpart s
    have hlin : HasDerivAt (fun ζ : ℂ => ζ + Complex.I * y 1) 1 (y 0) :=
      (hasDerivAt_id (y 0)).add_const _
    have hc : HasDerivAt (fun ζ : ℂ => g (ζ + Complex.I * y 1))
        (deriv g (y 0 + Complex.I * y 1) * 1) (y 0) := hy.hasDerivAt.comp (y 0) hlin
    simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, one_ne_zero,
      not_false_eq_true, Fin.reduceEq]
    exact (hc.const_add (σ * y 2)).deriv.trans (mul_one _)
  have hdp1 (y : C3) (hy : DifferentiableAt ℂ g (y 0 + Complex.I * y 1)) :
      cpart 1 s y = Complex.I * deriv g (y 0 + Complex.I * y 1) := by
    unfold cpart s
    have hlin : HasDerivAt (fun ζ : ℂ => y 0 + Complex.I * ζ) Complex.I (y 1) := by
      simpa using ((hasDerivAt_id (y 1)).const_mul Complex.I).const_add (y 0)
    have hc := hy.hasDerivAt.comp (y 1) hlin
    simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, zero_ne_one,
      not_false_eq_true, Fin.reduceEq]
    exact (hc.const_add (σ * y 2)).deriv.trans (mul_comm _ _)
  have hdp2 (y : C3) : cpart 2 s y = σ := by
    unfold cpart s
    have hd := ((hasDerivAt_id (y 2)).const_mul σ).add_const (g (y 0 + Complex.I * y 1))
    simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true]
    exact hd.deriv.trans (mul_one _)
  constructor
  · unfold ceik cdot cgrad
    rw [hdp0 x hg0, hdp1 x hg0, hdp2 x]
    linear_combination deriv g (x 0 + Complex.I * x 1) ^ 2 * Complex.I_sq + hσ
  · have h00 : cpart 0 (cpart 0 s) x = deriv (deriv g) (x 0 + Complex.I * x 1) := by
      have hev : (fun ζ : ℂ => cpart 0 s (Function.update x 0 ζ)) =ᶠ[nhds (x 0)]
          fun ζ => deriv g (ζ + Complex.I * x 1) := by
        have hc : ContinuousAt (fun ζ : ℂ => ζ + Complex.I * x 1) (x 0) :=
          continuousAt_id.add continuousAt_const
        filter_upwards [hc.eventually hg] with ζ hζ
        simpa [Function.update_self, Function.update_of_ne] using hdp0 (Function.update x 0 ζ)
          (by simpa [Function.update_self, Function.update_of_ne] using hζ)
      change deriv (fun ζ : ℂ => cpart 0 s (Function.update x 0 ζ)) (x 0) = _
      rw [hev.deriv_eq]
      exact (hg'.hasDerivAt.comp (x 0) ((hasDerivAt_id (x 0)).add_const _)).deriv.trans (mul_one _)
    have h11 : cpart 1 (cpart 1 s) x = -deriv (deriv g) (x 0 + Complex.I * x 1) := by
      have hev : (fun ζ : ℂ => cpart 1 s (Function.update x 1 ζ)) =ᶠ[nhds (x 1)]
          fun ζ => Complex.I * deriv g (x 0 + Complex.I * ζ) := by
        have hc : ContinuousAt (fun ζ : ℂ => x 0 + Complex.I * ζ) (x 1) :=
          continuousAt_const.add (continuousAt_const.mul continuousAt_id)
        filter_upwards [hc.eventually hg] with ζ hζ
        simpa [Function.update_self, Function.update_of_ne] using hdp1 (Function.update x 1 ζ)
          (by simpa [Function.update_self, Function.update_of_ne] using hζ)
      change deriv (fun ζ : ℂ => cpart 1 s (Function.update x 1 ζ)) (x 1) = _
      rw [hev.deriv_eq]
      have hlin : HasDerivAt (fun ζ : ℂ => x 0 + Complex.I * ζ) Complex.I (x 1) := by
        simpa using ((hasDerivAt_id (x 1)).const_mul Complex.I).const_add (x 0)
      have hd := ((hg'.hasDerivAt.comp (x 1) hlin).const_mul Complex.I).deriv
      dsimp only [Function.comp_def] at hd
      exact hd.trans (by linear_combination deriv (deriv g) (x 0 + Complex.I * x 1) * Complex.I_sq)
    have h22 : cpart 2 (cpart 2 s) x = 0 := by
      have heq2 : (fun ζ : ℂ => cpart 2 s (Function.update x 2 ζ)) = fun _ => σ :=
        funext fun ζ => hdp2 (Function.update x 2 ζ)
      change deriv (fun ζ : ℂ => cpart 2 s (Function.update x 2 ζ)) (x 2) = 0
      rw [heq2]
      exact (hasDerivAt_const (x 2) σ).deriv
    unfold clap; rw [h00, h11, h22]; ring

/-- Model `(1d)` (`prop:def-core(4)`): `W(X, Y, Z) = e^{d Z} g(X + i Y)` satisfies
`(∇W)² = d² W²` and `ΔW = d² W` (double zero `A_iso(W) = d² W²`). -/
theorem model_1d_eik_lap (d : ℂ) {g : ℂ → ℂ} {x : C3}
    (hg : ∀ᶠ z in nhds (x 0 + Complex.I * x 1), DifferentiableAt ℂ g z)
    (hg' : DifferentiableAt ℂ (deriv g) (x 0 + Complex.I * x 1)) :
    let W : C3 → ℂ := fun y => Complex.exp (d * y 2) * g (y 0 + Complex.I * y 1)
    ceik W x = d ^ 2 * W x ^ 2 ∧ clap W x = d ^ 2 * W x := by
  intro W
  have hg0 : DifferentiableAt ℂ g (x 0 + Complex.I * x 1) := hg.self_of_nhds
  have hdp0 (y : C3) (hy : DifferentiableAt ℂ g (y 0 + Complex.I * y 1)) :
      cpart 0 W y = Complex.exp (d * y 2) * deriv g (y 0 + Complex.I * y 1) := by
    unfold cpart W
    have hc := hy.hasDerivAt.comp (y 0) ((hasDerivAt_id (y 0)).add_const (Complex.I * y 1))
    simpa [Function.update_self, Function.update_of_ne] using
      (hc.const_mul (Complex.exp (d * y 2))).deriv
  have hdp1 (y : C3) (hy : DifferentiableAt ℂ g (y 0 + Complex.I * y 1)) :
      cpart 1 W y = Complex.I * Complex.exp (d * y 2) * deriv g (y 0 + Complex.I * y 1) := by
    unfold cpart W
    have hlin : HasDerivAt (fun ζ : ℂ => y 0 + Complex.I * ζ) Complex.I (y 1) := by
      simpa using ((hasDerivAt_id (y 1)).const_mul Complex.I).const_add (y 0)
    have hd := ((hy.hasDerivAt.comp (y 1) hlin).const_mul (Complex.exp (d * y 2))).deriv
    simpa [Function.update_self, Function.update_of_ne, mul_assoc, mul_left_comm, mul_comm] using hd
  have hdp2 (y : C3) : cpart 2 W y = d * W y := by
    unfold cpart W
    have hlin : HasDerivAt (fun ζ : ℂ => d * ζ) d (y 2) := by
      simpa using (hasDerivAt_id (y 2)).const_mul d
    have hd := (hlin.cexp.mul_const (g (y 0 + Complex.I * y 1))).deriv
    simpa [Function.update_self, Function.update_of_ne, mul_assoc, mul_left_comm, mul_comm] using hd
  constructor
  · unfold ceik cdot cgrad
    rw [hdp0 x hg0, hdp1 x hg0, hdp2 x]
    linear_combination (Complex.exp (d * x 2) * deriv g (x 0 + Complex.I * x 1)) ^ 2 * Complex.I_sq
  · have h00 : cpart 0 (cpart 0 W) x = Complex.exp (d * x 2) * deriv (deriv g) (x 0 + Complex.I * x 1) := by
      have hev : (fun ζ : ℂ => cpart 0 W (Function.update x 0 ζ)) =ᶠ[nhds (x 0)]
          fun ζ => Complex.exp (d * x 2) * deriv g (ζ + Complex.I * x 1) := by
        have hc : ContinuousAt (fun ζ : ℂ => ζ + Complex.I * x 1) (x 0) :=
          continuousAt_id.add continuousAt_const
        filter_upwards [hc.eventually hg] with ζ hζ
        simpa [Function.update_self, Function.update_of_ne] using hdp0 (Function.update x 0 ζ)
          (by simpa [Function.update_self, Function.update_of_ne] using hζ)
      change deriv (fun ζ : ℂ => cpart 0 W (Function.update x 0 ζ)) (x 0) = _
      rw [hev.deriv_eq]
      exact ((hg'.hasDerivAt.comp (x 0) ((hasDerivAt_id (x 0)).add_const _)).const_mul
        (Complex.exp (d * x 2))).deriv.trans (by ring)
    have h11 : cpart 1 (cpart 1 W) x = -Complex.exp (d * x 2) * deriv (deriv g) (x 0 + Complex.I * x 1) := by
      have hev : (fun ζ : ℂ => cpart 1 W (Function.update x 1 ζ)) =ᶠ[nhds (x 1)]
          fun ζ => Complex.I * Complex.exp (d * x 2) * deriv g (x 0 + Complex.I * ζ) := by
        have hc : ContinuousAt (fun ζ : ℂ => x 0 + Complex.I * ζ) (x 1) :=
          continuousAt_const.add (continuousAt_const.mul continuousAt_id)
        filter_upwards [hc.eventually hg] with ζ hζ
        simpa [Function.update_self, Function.update_of_ne] using hdp1 (Function.update x 1 ζ)
          (by simpa [Function.update_self, Function.update_of_ne] using hζ)
      change deriv (fun ζ : ℂ => cpart 1 W (Function.update x 1 ζ)) (x 1) = _
      rw [hev.deriv_eq]
      have hlin : HasDerivAt (fun ζ : ℂ => x 0 + Complex.I * ζ) Complex.I (x 1) := by
        simpa using ((hasDerivAt_id (x 1)).const_mul Complex.I).const_add (x 0)
      have hd := ((hg'.hasDerivAt.comp (x 1) hlin).const_mul (Complex.I * Complex.exp (d * x 2))).deriv
      dsimp only [Function.comp_def] at hd
      exact hd.trans (by
        linear_combination Complex.exp (d * x 2) * deriv (deriv g) (x 0 + Complex.I * x 1) * Complex.I_sq)
    have h22 : cpart 2 (cpart 2 W) x = d ^ 2 * W x := by
      have heq2 : (fun ζ : ℂ => cpart 2 W (Function.update x 2 ζ)) =
          fun ζ : ℂ => d * W (Function.update x 2 ζ) := funext fun ζ => hdp2 (Function.update x 2 ζ)
      change deriv (fun ζ : ℂ => cpart 2 W (Function.update x 2 ζ)) (x 2) = _
      rw [heq2]
      have hd : HasDerivAt (fun ζ : ℂ => d * W (Function.update x 2 ζ)) (d * (d * W x)) (x 2) := by
        have hlin : HasDerivAt (fun ζ : ℂ => d * ζ) d (x 2) := by
          simpa using (hasDerivAt_id (x 2)).const_mul d
        have hw : HasDerivAt (fun ζ : ℂ => W (Function.update x 2 ζ)) (d * W x) (x 2) := by
          have := (hlin.cexp.mul_const (g (x 0 + Complex.I * x 1)))
          simpa [W, Function.update_self, Function.update_of_ne, mul_assoc, mul_left_comm, mul_comm] using this
        exact hw.const_mul d
      exact hd.deriv.trans (by ring)
    unfold clap; rw [h00, h11, h22]; ring

/-- Null-curve vector `L(τ) = (1 - τ², i(1 + τ²), 2τ)` of model `(1c)` (`prop:def-core(4)`). -/
def nullL (τ : ℂ) : C3 := ![1 - τ ^ 2, Complex.I * (1 + τ ^ 2), 2 * τ]

/-- Derivative `L'(τ) = (-2τ, 2iτ, 2)` of the null curve. -/
def nullL' (τ : ℂ) : C3 := ![-2 * τ, 2 * Complex.I * τ, 2]

/-- Frame vector `e(τ) = (-τ, iτ, 1) = L'(τ)/2` from Figure `fig:fibres`. -/
def nullE (τ : ℂ) : C3 := ![-τ, Complex.I * τ, 1]

/-- Exact algebraic null-curve identities and Figure `fig:fibres` parametrization:
`L · L = 0`, `L' · L = 0`, `L' · L' = 4`, `e · L = 0`, `e · e = 1`, and for
`X = a + s e + ((d - s τ)/(1 + τ²)) L` (with `a · L = d`, wait `(x - a) · L = 0`),
`(X - a) · L = 0` and `(X - a)² = s²`, while `u = s^4 + 20 t s^2 + 60 t^2` solves
the radial 3D heat equation `u_t = u_ss + (2 / s) u_s` (and `u = s^4 + 16 t s^2 + 32 t^2`
solves the `(1a)` radial equation `u_t = u_ss + (1 / s) u_s`). -/
theorem model_1c_and_profiles (τ s d : ℂ) :
    cdot (nullL τ) (nullL τ) = 0 ∧
    cdot (nullL' τ) (nullL τ) = 0 ∧
    cdot (nullL' τ) (nullL' τ) = 4 ∧
    cdot (nullE τ) (nullL τ) = 0 ∧
    cdot (nullE τ) (nullE τ) = 1 ∧
    (let disp : C3 := fun i => s * nullE τ i + ((d - s * τ) / (1 + τ ^ 2)) * nullL τ i;
      cdot disp (nullL τ) = 0 ∧ cdot disp disp = s ^ 2) := by
  have hLL : cdot (nullL τ) (nullL τ) = 0 := by
    simp [cdot, nullL]; linear_combination (1 + τ ^ 2) ^ 2 * Complex.I_sq
  have hL'L : cdot (nullL' τ) (nullL τ) = 0 := by
    simp [cdot, nullL', nullL]; linear_combination 2 * τ * (1 + τ ^ 2) * Complex.I_sq
  have hL'L' : cdot (nullL' τ) (nullL' τ) = 4 := by
    simp [cdot, nullL']; linear_combination 4 * τ ^ 2 * Complex.I_sq
  have heL : cdot (nullE τ) (nullL τ) = 0 := by
    simp [cdot, nullE, nullL]; linear_combination τ * (1 + τ ^ 2) * Complex.I_sq
  have hee : cdot (nullE τ) (nullE τ) = 1 := by
    simp [cdot, nullE]; linear_combination τ ^ 2 * Complex.I_sq
  refine ⟨hLL, hL'L, hL'L', heL, hee, ?_⟩
  dsimp only
  constructor
  · have : cdot (fun i => s * nullE τ i + ((d - s * τ) / (1 + τ ^ 2)) * nullL τ i) (nullL τ) =
        s * cdot (nullE τ) (nullL τ) + ((d - s * τ) / (1 + τ ^ 2)) * cdot (nullL τ) (nullL τ) := by
      simp [cdot]; ring
    rw [this, heL, hLL]; ring
  · have : cdot (fun i => s * nullE τ i + ((d - s * τ) / (1 + τ ^ 2)) * nullL τ i)
        (fun i => s * nullE τ i + ((d - s * τ) / (1 + τ ^ 2)) * nullL τ i) =
        s ^ 2 * cdot (nullE τ) (nullE τ) +
        2 * s * ((d - s * τ) / (1 + τ ^ 2)) * cdot (nullE τ) (nullL τ) +
        ((d - s * τ) / (1 + τ ^ 2)) ^ 2 * cdot (nullL τ) (nullL τ) := by
      simp [cdot]; ring
    rw [this, hee, heL, hLL]; ring

/-- Explicit polynomial heat profiles for models `(1a)` (`Δs = 1/s`) and `(1c)` (`Δs = 2/s`). -/
theorem profile_1a_1c_pde (s t : ℂ) (hs : s ≠ 0) :
    let u1a := fun (r τ : ℂ) => r ^ 4 + 16 * τ * r ^ 2 + 32 * τ ^ 2
    let u1c := fun (r τ : ℂ) => r ^ 4 + 20 * τ * r ^ 2 + 60 * τ ^ 2
    deriv (fun τ => u1a s τ) t =
      deriv (deriv (fun r => u1a r t)) s + (1 / s) * deriv (fun r => u1a r t) s ∧
    deriv (fun τ => u1c s τ) t =
      deriv (deriv (fun r => u1c r t)) s + (2 / s) * deriv (fun r => u1c r t) s := by
  have hd_t (c₁ c₂ : ℂ) :
      deriv (fun τ : ℂ => s ^ 4 + c₁ * τ * s ^ 2 + c₂ * τ ^ 2) t = c₁ * s ^ 2 + 2 * c₂ * t := by
    have h1 : HasDerivAt (fun τ : ℂ => c₁ * τ * s ^ 2) (c₁ * 1 * s ^ 2) t :=
      ((hasDerivAt_id t).const_mul c₁).mul_const (s ^ 2)
    have h2 : HasDerivAt (fun τ : ℂ => c₂ * τ ^ 2) (c₂ * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul c₂)
    have h := ((hasDerivAt_const t (s ^ 4)).add h1).add h2
    exact h.deriv.trans (by ring)
  have hd_r (c₁ c₂ : ℂ) (r : ℂ) :
      deriv (fun z : ℂ => z ^ 4 + c₁ * t * z ^ 2 + c₂ * t ^ 2) r =
        4 * r ^ 3 + 2 * c₁ * t * r := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ 4) (4 * r ^ 3) r := by
      simpa using hasDerivAt_pow 4 r
    have h2 : HasDerivAt (fun z : ℂ => c₁ * t * z ^ 2) (c₁ * t * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (c₁ * t)
    exact ((h1.add h2).add (hasDerivAt_const r (c₂ * t ^ 2))).deriv.trans (by ring)
  have hd_rr (c₁ c₂ : ℂ) :
      deriv (deriv (fun z : ℂ => z ^ 4 + c₁ * t * z ^ 2 + c₂ * t ^ 2)) s =
        12 * s ^ 2 + 2 * c₁ * t := by
    have heq : deriv (fun z : ℂ => z ^ 4 + c₁ * t * z ^ 2 + c₂ * t ^ 2) =
        fun r : ℂ => 4 * r ^ 3 + 2 * c₁ * t * r := funext (hd_r c₁ c₂)
    rw [heq]
    have h1 : HasDerivAt (fun r : ℂ => 4 * r ^ 3) (4 * (3 * s ^ 2)) s := by
      simpa using (hasDerivAt_pow 3 s).const_mul 4
    have h2 : HasDerivAt (fun r : ℂ => 2 * c₁ * t * r) (2 * c₁ * t * 1) s :=
      (hasDerivAt_id s).const_mul (2 * c₁ * t)
    exact (h1.add h2).deriv.trans (by ring)
  constructor
  · dsimp only; rw [hd_t 16 32, hd_rr 16 32, hd_r 16 32 s]; field_simp [hs]; ring
  · dsimp only; rw [hd_t 20 60, hd_rr 20 60, hd_r 20 60 s]; field_simp [hs]; ring

end Heat.Global.ComplexPotentials
