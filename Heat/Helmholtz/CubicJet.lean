module

public import Heat.Helmholtz.RadialJet
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! In image coordinates, the fixed-value arc preserves the sign
of the imaginary component near a nonreal point. Squaring gives its
first and second derivatives without choosing a complex square root. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


def ratio (c v t : ℝ) := (c + (v^2-c)*Real.exp (-2*t))/v^2
def imag (c v t : ℝ) := v * Real.sqrt (ratio c v t)
def path (c : ℝ) (z : ℂ) (t : ℝ) := wave (-1) t * z.re + (imag c z.im t : ℂ) * I

variable {c v : ℝ} {z : ℂ}

lemma ratio_zero (c : ℝ) (hv : v ≠ 0) : ratio c v 0 = 1 := by
  unfold ratio
  rw [mul_zero,Real.exp_zero,mul_one,show c+(v^2-c) = v^2 by ring,div_self (by positivity)]

lemma imag_zero (c : ℝ) (hv : v ≠ 0) : imag c v 0 = v := by
  simp [imag,ratio_zero c hv]

lemma path_zero (c : ℝ) (hv : z.im ≠ 0) : path c z 0 = z := by
  simp [path,imag_zero c hv]

lemma ratio_diff (c v : ℝ) : ContDiff ℝ 2 (ratio c v) := by
  unfold ratio
  fun_prop

lemma imag_diff (c : ℝ) (hv : v ≠ 0) : ContDiffAt ℝ 2 (imag c v) 0 :=
  contDiffAt_const.mul ((ratio_diff c v).contDiffAt.sqrt (by rw [ratio_zero c hv]; norm_num))

lemma imag_sq (c : ℝ) (hv : v ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), (imag c v t)^2 = c+(v^2-c)*Real.exp (-2*t) := by
  have h : 0 < ratio c v 0 := by rw [ratio_zero c hv]; norm_num
  filter_upwards [(ratio_diff c v).continuous.continuousAt.eventually
    (isOpen_Ioi.mem_nhds h)] with t ht
  rw [imag,mul_pow,Real.sq_sqrt (show 0 ≤ ratio c v t from le_of_lt ht),ratio]
  field_simp

lemma has_jet {f : ℝ → ℂ} (hf : ContDiffAt ℝ 2 f 0) : ∃ u v, Jet f u v := by
  have hh : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by norm_num)
  exact ⟨_,_,deriv f,(hf.eventually (by simp)).mono fun _ h =>
    (h.differentiableAt (by decide)).hasDerivAt,rfl,(hh.differentiableAt (by decide)).hasDerivAt⟩

lemma const_jet (a : ℂ) : Jet (fun _ => a) 0 0 :=
  ⟨fun _ => 0,Eventually.of_forall (fun t => hasDerivAt_const t a),rfl,hasDerivAt_const _ _⟩

lemma velocity {b d c v : ℂ} (hv : v ≠ 0) (h₁ : b*v+v*b = 0 + -2*(v^2-c))
    (h₂ : d*v + 2*b*b + v*d = 0 + (-2)^2*(v^2-c)) :
    b = -v+c/v ∧ d = v-c^2/v^3 := by
  have hb : b = -v+c/v := by
    field_simp
    linear_combination h₁ / 2
  rw [hb] at h₂
  refine ⟨hb,?_⟩
  field_simp at h₂ ⊢
  linear_combination h₂ / 2

lemma imag_jet (c : ℝ) (hv : v ≠ 0) :
    Jet (fun t => (imag c v t : ℂ)) (-(v:ℂ)+c/v) ((v:ℂ)-(c:ℂ)^2/(v:ℂ)^3) := by
  have hd : ContDiffAt ℝ 2 (fun t => (imag c v t : ℂ)) 0 :=
    (ofRealCLM.contDiff.contDiffAt.comp 0 (imag_diff c hv))
  obtain ⟨u,d,h⟩ := has_jet hd
  have hh : (fun t => (imag c v t:ℂ) * imag c v t) =ᶠ[𝓝 0]
      fun t => (c:ℂ) + wave (-2) t * ((v:ℂ)^2-c) := by
    filter_upwards [imag_sq c hv] with t ht
    rw [← sq,← ofReal_pow,ht,wave,ofReal_add,ofReal_mul,ofReal_sub,ofReal_pow,mul_comm]
  have hc := (const_jet c).add ((wave_jet (-2)).mul_const ((v:ℂ)^2-c))
  obtain ⟨h₁,h₂⟩ := (h.mul h).unique hc hh
  simp only [imag_zero c hv,ofReal_neg,ofReal_ofNat] at h₁ h₂
  obtain ⟨e,f⟩ := velocity (by exact_mod_cast hv) h₁ h₂
  exact h.rename e f

def speed (c x y : ℂ) := x+2*c/(x-y)
def acceleration (c x y : ℂ) := x-8*c^2/(x-y)^3

lemma one_over (hz : z.im ≠ 0) : 1 / (z-conj z) = -I/(2*(z.im:ℂ)) := by
  have h : z - conj z = 2*(z.im:ℂ)*I := by
    apply Complex.ext <;> simp
    ring
  have hn : (z.im:ℂ) ≠ 0 := by exact_mod_cast hz
  rw [h]
  field_simp
  simp

lemma path_jet (c : ℝ) (hz : z.im ≠ 0) :
    Jet (path c z) (-speed c z (conj z)) (acceleration c z (conj z)) := by
  apply (((wave_jet (-1)).mul_const z.re).add ((imag_jet c hz).mul_const I)).rename
  · rw [speed,div_eq_mul_one_div (2*(c:ℂ)),one_over hz,ofReal_neg,ofReal_one]
    linear_combination -(re_add_im z)
  rw [acceleration,div_eq_mul_one_div (8*(c:ℂ)^2),show 1 / (z - conj z)^3 = (-I/(2*(z.im:ℂ)))^3 by rw [← one_over hz,div_pow,one_pow],
    ofReal_neg,ofReal_one]
  have h : I ^ 3 = -I := by rw [pow_succ,I_sq,neg_one_mul]
  rw [div_pow,show (-I)^3 = I by linear_combination -h]
  linear_combination (re_add_im z)

end Heat.Helmholtz.Hol.Cube
