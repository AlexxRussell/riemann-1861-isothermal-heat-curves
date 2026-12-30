module

public import Heat.Helmholtz.Bessel
public import Heat.Helmholtz.Parametric

@[expose] public section

/-! The screw-reduced Helmholtz equation diagonalizes into regular radial
Bessel equations. The zero frequency and zero spectral parameter are included. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Set Filter MeasureTheory
open scoped Topology NNReal

def eulerFamily (S : ℝ → ℝ → ℂ) (r θ : ℝ) := (r:ℂ) * S r θ

def spectrum (μ q : ℝ) (n : ℤ) : ℂ := μ + (n:ℂ)^2 / (q:ℂ)^2

structure DiskEquation (R μ q : ℝ) (F S A D H : ℝ → ℝ → ℂ) : Prop where
  value_cont : ContinuousFamily (Ioo (-R) R) F
  speed_cont : ContinuousFamily (Ioo (-R) R) S
  accel_cont : ContinuousFamily (Ioo (-R) R) A
  bend_cont : ContinuousFamily (Ioo (-R) R) H
  period₁ : ∀ r, Function.Periodic (F r) period
  period₂ : ∀ r, Function.Periodic (D r) period
  radial : ∀ r ∈ Ioo (-R) R, ∀ θ, HasDerivAt (fun s => F s θ) (S r θ) r
  radial₂ : ∀ r ∈ Ioo (-R) R, ∀ θ, HasDerivAt (fun s => eulerFamily S s θ) (A r θ) r
  angle : ∀ r ∈ Ioo (-R) R, ∀ θ, HasDerivAt (F r) (D r θ) θ
  angle₂ : ∀ r ∈ Ioo (-R) R, ∀ θ, HasDerivAt (D r) (H r θ) θ
  equation : ∀ r ∈ Ioo (-R) R, ∀ θ,
    (r:ℂ) * A r θ = μ * (r:ℂ)^2 * F r θ - (1 + (r:ℂ)^2 / (q:ℂ)^2) * H r θ

variable {R μ q r : ℝ} {F S A D H : ℝ → ℝ → ℂ}

lemma abs_sq (n : ℤ) : (n.natAbs:ℂ)^2 = (n:ℂ)^2 := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,← Int.cast_pow,sq_abs,Int.cast_pow]

lemma euler_coeff (S : ℝ → ℝ → ℂ) (r : ℝ) (n : ℤ) :
    freq (eulerFamily S r) n = (r:ℂ) * freq (S r) n := freq_scale (S r) _ _

namespace DiskEquation

variable (d : DiskEquation R μ q F S A D H)
include d

lemma euler_cont : ContinuousFamily (Ioo (-R) R) (eulerFamily S) :=
  fun _ ht θ => (Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul
    (d.speed_cont _ ht θ)

lemma first (hr : r ∈ Ioo (-R) R) (n : ℤ) :
    HasDerivAt (fun s => freq (F s) n) (freq (S r) n) r :=
  freq_d (isOpen_Ioo.mem_nhds hr) d.value_cont d.speed_cont d.radial n

lemma second (hr : r ∈ Ioo (-R) R) (n : ℤ) :
    HasDerivAt (fun s => freq (eulerFamily S s) n) (freq (A r) n) r :=
  freq_d (isOpen_Ioo.mem_nhds hr) d.euler_cont d.accel_cont d.radial₂ n

lemma coeff (hr : r ∈ Ioo (-R) R) (n : ℤ) :
    (r:ℂ) * freq (A r) n = multiplier n.natAbs (spectrum μ q n) r * freq (F r) n := by
  have he := freq_second (d.period₁ r) (d.period₂ r) (d.bend_cont.cont hr)
    (d.angle r hr) (d.angle₂ r hr) n
  rw [← freq_scale,funext (d.equation r hr),freq_sub
    (f := fun θ => (μ:ℂ) * (r:ℂ)^2 * F r θ)
    (g := fun θ => (1 + (r:ℂ)^2 / (q:ℂ)^2) * H r θ)
    (continuous_const.mul (d.value_cont.cont hr)) (continuous_const.mul (d.bend_cont.cont hr)),
    freq_scale,freq_scale,he,multiplier,abs_sq,spectrum]
  ring

theorem radial_system (hR : 0 < R) (n : ℤ) :
    RadialSystem R (multiplier n.natAbs (spectrum μ q n))
      (fun r => freq (F r) n) (fun r => freq (eulerFamily S r) n) := by
  have h₀ : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  have hi : Ioo 0 R ⊆ Ioo (-R) R := Ioo_subset_Ioo h₀.1.le le_rfl
  refine ⟨(d.first h₀ n).continuousAt,(d.second h₀ n).continuousAt,?_,?_,?_⟩
  · simp only [euler_coeff,Complex.ofReal_zero,zero_mul]
  · intro t ht
    apply (d.first (hi ht) n).congr_deriv
    have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    rw [euler_coeff,mul_div_cancel_left₀ _ hn]
  intro t ht
  apply (d.second (hi ht) n).congr_deriv
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr ht.1.ne'),mul_comm,d.coeff (hi ht)]

theorem expansion (hR : 0 < R) :
    ∃ c : ℤ → ℂ, ∀ r ∈ Ico 0 R, ∀ θ,
      HasSum (fun n => c n * regularBessel n.natAbs (spectrum μ q n) r * wave n θ)
        (F r θ) := by
  choose c hc using fun n => regular_solution hR (d.radial_system hR n)
  refine ⟨c,fun r hr θ => ?_⟩
  have hi : r ∈ Ioo (-R) R := ⟨(neg_lt_zero.mpr hR).trans_le hr.1,hr.2⟩
  apply (reconstruct (d.period₁ r) (d.period₂ r) (d.bend_cont.cont hi)
    (d.angle r hi) (d.angle₂ r hi) θ).congr_fun
  exact fun n => congrArg (· * wave n θ) (hc n r hr).symm

end DiskEquation

end Heat.Helmholtz.Cyl
