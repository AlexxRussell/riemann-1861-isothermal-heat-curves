module

public import Heat.Helmholtz.Parametric
public import Heat.Helmholtz.Calculus
public import Mathlib.Analysis.Analytic.CPolynomial

@[expose] public section

/-! A finite angular Fourier spectrum on every chord. The property is
inherited by all directional derivatives and gives the interior polynomial
estimates used for normal convergence of the real Taylor expansion. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {f g : ℝ → ℂ} {a : Scalar} {n : ℕ}

lemma freq_add (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    freq (fun θ => f θ + g θ) k = freq f k + freq g k := by
  simp only [freq_integral,mul_add]
  rw [intervalIntegral.integral_add,smul_add]
  · exact ((wave_continuous (-k)).mul hf).intervalIntegrable _ _
  exact ((wave_continuous (-k)).mul hg).intervalIntegrable _ _

lemma freq_shift (g : ℝ → ℂ) (m k : ℤ) :
    freq (fun θ => wave m θ * g θ) k = freq g (k-m) := by
  have he (θ : ℝ) : wave (-k) θ * wave m θ = wave (-(k-m)) θ := by
    rw [wave,wave,wave,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [freq_integral,← mul_assoc,he]

lemma cos_wave (θ : ℝ) :
    (cos θ : ℂ) = (2:ℂ)⁻¹ * (wave 1 θ + wave (-1) θ) := by
  rw [Complex.ofReal_cos,Complex.cos,wave,wave]
  push_cast
  ring_nf

lemma freq_cos (hg : Continuous g) (k : ℤ) :
    freq (fun θ => (cos θ:ℂ) * g θ) k = (2:ℂ)⁻¹ * (freq g (k-1) + freq g (k+1)) := by
  simp only [cos_wave,mul_assoc,add_mul]
  rw [freq_scale,freq_add (f := fun θ => wave 1 θ * g θ)
    (g := fun θ => wave (-1) θ * g θ)
    ((wave_continuous _).mul hg) ((wave_continuous _).mul hg),freq_shift,freq_shift,sub_neg_eq_add]

lemma freq_const (z : ℂ) {k : ℤ} (hk : k ≠ 0) : freq (fun _ => z) k = 0 := by
  have he := freq_deriv (f := fun _ => z) (g := fun _ => 0)
    (fun _ => rfl) continuous_const (fun θ => hasDerivAt_const θ z) k
  have hz : freq (fun _ => 0) k = 0 := by simp [freq_integral]
  rw [hz] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk))

def chord (a : Scalar) (x u : Point) (θ : ℝ) : ℂ := a (x + cos θ • u)

structure Band (n : ℕ) (a : Scalar) : Prop where
  analytic : ∀ x, AnalyticAt ℝ a x
  zero : ∀ x u : Point, ∀ k : ℤ, n < k.natAbs → freq (chord a x u) k = 0

lemma chord_continuous (ha : Continuous a) (x u : Point) : Continuous (chord a x u) := by
  exact Complex.continuous_ofReal.comp (ha.comp
    (continuous_const.add (continuous_cos.smul continuous_const)))

lemma Band.derivative (h : Band n a) (v : Point) : Band n (D v a) := by
  refine ⟨fun x => anaD (h.analytic x) _,fun x u k hk => ?_⟩
  let P := fun (t θ : ℝ) => x + t • v + cos θ • u
  have hp : Continuous (Function.uncurry P) := by unfold Function.uncurry P; fun_prop
  have hh (b : Scalar) (hb : ∀ y, AnalyticAt ℝ b y) :
      ContinuousFamily univ (fun t => chord b (x+t • v) u) := by
    intro t _ θ
    exact Complex.continuous_ofReal.continuousAt.comp
      ((hb (P t θ)).continuousAt.comp (f := Function.uncurry P) (x := (t,θ)) hp.continuousAt)
  have hd (t : ℝ) (_ : t ∈ (univ : Set ℝ)) (θ : ℝ) :
      HasDerivAt (fun s => chord a (x+s • v) u θ) (chord (D v a) (x+t • v) u θ) t := by
    have he := (((hasDerivAt_id' t).smul_const v).const_add x).add_const (cos θ • u)
    rw [one_smul] at he
    exact ((h.analytic (P t θ)).differentiableAt.hasFDerivAt.comp_hasDerivAt t he).ofReal_comp
  have he := freq_d (r := 0) univ_mem (hh a h.analytic)
    (hh (D v a) (fun y => anaD (h.analytic _) _)) hd k
  have hz : (fun s : ℝ => freq (chord a (x+s • v) u) k) = fun _ => 0 :=
    funext fun _ => h.zero _ _ _ hk
  rw [hz,zero_smul,add_zero] at he
  exact he.unique (hasDerivAt_const _ _)

abbrev FormN (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => Point) ℝ

def diag (A : FormN n) (x : Point) := A (fun _ => x)

lemma diag_analytic (A : FormN n) (x : Point) : AnalyticAt ℝ (diag A) x := by
  exact A.analyticAt.comp (f := fun y : Point => fun _ : Fin n => y)
    (analyticAt_pi_iff.mpr fun _ => analyticAt_id)

lemma diag_split (A : FormN (n+1)) (x u : Point) (θ : ℝ) :
    chord (diag A) x u θ = chord (diag (A.curryLeft x)) x u θ +
      (cos θ:ℂ) * chord (diag (A.curryLeft u)) x u θ := by
  let y := x + cos θ • u
  have hh : A (fun _ => y) = A.curryLeft y (fun _ => y) := by
    rw [ContinuousMultilinearMap.curryLeft_apply]
    apply congrArg A
    funext i
    cases i using Fin.cases <;> simp
  have he : A.curryLeft y = A.curryLeft x + cos θ • A.curryLeft u := by
    unfold y
    rw [map_add,map_smul]
  unfold chord diag
  rw [hh,he]
  simp [y]

lemma diag_band (A : FormN n) : Band n (diag A) := by
  refine ⟨diag_analytic A,fun x u k hk => ?_⟩
  induction n generalizing k with
  | zero =>
    have he : chord (diag A) x u = fun _ => (diag A x:ℂ) := by
      funext θ
      exact congrArg Complex.ofReal (congrArg A (Subsingleton.elim _ _))
    rw [he]
    exact freq_const _ (by omega)
  | succ n ih =>
    have hc (v) := chord_continuous (a := diag (A.curryLeft v))
      (continuous_iff_continuousAt.mpr fun y => (diag_analytic _ y).continuousAt) x u
    have hh : Continuous (fun θ => (cos θ:ℂ) * chord (diag (A.curryLeft u)) x u θ) :=
      (Complex.continuous_ofReal.comp continuous_cos).mul (hc u)
    rw [funext (diag_split A x u),freq_add (hc x) hh,freq_cos (hc u),
      ih (A.curryLeft x) k (by omega),ih (A.curryLeft u) (k-1) (by omega),
      ih (A.curryLeft u) (k+1) (by omega)]
    ring

end Heat.Helmholtz.Taylor
