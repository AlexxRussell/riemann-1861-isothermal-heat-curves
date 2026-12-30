module

public import Heat.Helmholtz.RadialJet
public import Heat.Helmholtz.Residue

@[expose] public section

/-! The anisotropic orbit in image coordinates and the Euler equation
forced by two exponential modes on each orbit. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


def mean (α β : ℝ) : ℂ := ((α:ℂ) + β)/2
def gap (α β : ℝ) : ℂ := ((α:ℂ) - β)/2

def accel (A B x y : ℂ) := (A^2+B^2)*x + 2*A*B*y

def moving (α β : ℝ) (z : ℂ) (t : ℝ) :=
  wave (-α) t * ((z + conj z)/2) + wave (-β) t * ((z-conj z)/2)

@[simp] lemma moving_zero (α β : ℝ) (z : ℂ) : moving α β z 0 = z := by
  simp only [moving,wave_zero]
  ring

lemma moving_re (α β : ℝ) (z : ℂ) (t : ℝ) :
    (moving α β z t).re = Real.exp (-α * t) * z.re := by
  simp [moving,wave,-ofReal_exp]

lemma moving_im (α β : ℝ) (z : ℂ) (t : ℝ) :
    (moving α β z t).im = Real.exp (-β * t) * z.im := by
  simp [moving,wave,-ofReal_exp]

lemma moving_jet (α β : ℝ) (z : ℂ) :
    Jet (moving α β z) (-euler (mean α β) (gap α β) z (conj z))
      (accel (mean α β) (gap α β) z (conj z)) := by
  apply (((wave_jet (-α)).mul_const ((z + conj z)/2)).add
    ((wave_jet (-β)).mul_const ((z-conj z)/2))).rename
  · simp only [mean,gap,euler,ofReal_neg]; ring
  simp only [mean,gap,accel,ofReal_neg]; ring

def TwoWave (α β : ℝ) (f : ℝ → ℂ) :=
  ∃ c d : ℂ, ∀ᶠ t in 𝓝 (0:ℝ), f t = wave (2*α) t*c + wave (2*β) t*d

lemma wave_ode {α β : ℝ} {f : ℝ → ℂ} {u v : ℂ} (hf : Jet f u v) (he : TwoWave α β f) :
    v - 4 * mean α β * u + 4 * ((mean α β)^2 - (gap α β)^2) * f 0 = 0 := by
  obtain ⟨c,d,hh⟩ := he
  have h := ((wave_jet (2*α)).mul_const c).add ((wave_jet (2*β)).mul_const d)
  obtain ⟨hu,hv⟩ := hf.unique h hh
  rw [hu,hv,hh.self_of_nhds,wave_zero,wave_zero]
  simp only [mean,gap,ofReal_mul,ofReal_ofNat]
  ring

def quotOne (k : ℂ → ℂ) (z : ℂ) := deriv k z / k z
def quotTwo (k : ℂ → ℂ) (z : ℂ) := deriv (deriv k) z / k z

lemma quotient_rule {k : ℂ → ℂ} {z : ℂ} (hk : AnalyticAt ℂ k z) (hn : k z ≠ 0) :
    quotTwo k z = deriv (quotOne k) z + quotOne k z ^ 2 := by
  have h := hk.deriv.differentiableAt.hasDerivAt.div hk.differentiableAt.hasDerivAt hn
  change deriv (deriv k) z / k z = deriv (deriv k / k) z + (deriv k z / k z)^2
  rw [h.deriv]
  field_simp
  ring

end Heat.Helmholtz.Hol
