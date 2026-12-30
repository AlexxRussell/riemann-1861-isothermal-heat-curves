module

public import Heat.Helmholtz.CubicJet
public import Heat.Helmholtz.CubicStationary
public import Heat.Helmholtz.EulerDiagonal

@[expose] public section

/-! Two exponential modes on the lifted arcs would force the
impossible polarized stationary equation. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


lemma speed_aa {x y : ℂ} (h : x ≠ y) (c : ℂ) :
    aa c x y = (x-y)^3 * speed c x y ^ 2 := by
  have hn := sub_ne_zero.mpr h
  unfold aa speed
  field_simp

lemma speed_cc {x y : ℂ} (h : x ≠ y) (c : ℂ) :
    cc c x y = (x-y)^3 * (2*speed c x y*speed c y x) := by
  have hn := sub_ne_zero.mpr h
  unfold cc speed
  rw [show y-x = -(x-y) by ring]
  field_simp
  ring

lemma speed_dd {x y : ℂ} (h : x ≠ y) (c : ℂ) :
    dd c x y = (x-y)^3 * (acceleration c x y + 6 * speed c x y) := by
  have hn := sub_ne_zero.mpr h
  unfold dd acceleration speed
  field_simp
  ring

def reduced (c x y u g v h : ℂ) :=
  speed c x y ^ 2 * u + speed c y x ^ 2 * v +
    2*speed c x y*speed c y x*g*h +
    (acceleration c x y + 6*speed c x y)*g +
    (acceleration c y x + 6*speed c y x)*h + 8

lemma clear_eqn {x y : ℂ} (hn : x ≠ y) (c u g v h : ℂ) :
    eqn c x y u g v h = (x-y)^3*reduced c x y u g v h := by
  unfold eqn reduced
  rw [speed_aa hn,speed_aa hn.symm,speed_cc hn,speed_dd hn,speed_dd hn.symm]
  rw [show (y-x)^3 = -(x-y)^3 by ring]
  ring

variable {k : ℂ → ℂ} {z : ℂ} {c : ℝ}

lemma post_jet_cube (hk : AnalyticAt ℂ k z) (hn : k z ≠ 0) (hz : z.im ≠ 0) (c : ℝ) :
    Jet (fun t => k (path c z t)) (-speed c z (conj z) * quotOne k z * k z)
      ((speed c z (conj z)^2 * quotTwo k z + acceleration c z (conj z)*quotOne k z)*k z) := by
  have h : AnalyticAt ℂ k (path c z 0) := by rwa [path_zero c hz]
  apply ((path_jet c hz).post h).rename
  · rw [path_zero c hz]
    unfold quotOne
    field_simp
  rw [path_zero c hz]
  unfold quotOne quotTwo
  field_simp

lemma conj_speed (c : ℝ) (z : ℂ) :
    conj (speed c z (conj z)) = speed c (conj z) z := by
  simp [speed,map_ofNat]

lemma conj_acceleration (c : ℝ) (z : ℂ) :
    conj (acceleration c z (conj z)) = acceleration c (conj z) z := by
  simp [acceleration,map_ofNat]

def cubeMass (c : ℝ) (k : ℂ → ℂ) (z : ℂ) (t : ℝ) :=
  k (path c z t) * conj (k (path c z t))

lemma from_cube_mass (hk : AnalyticAt ℂ k z) (hn : k z ≠ 0) (hz : z.im ≠ 0)
    (he : TwoWave 1 2 (cubeMass c k z)) :
    diag c (quotTwo k) (quotOne k) z = 0 := by
  have h := post_jet_cube hk hn hz c
  have hw := wave_ode (h.mul h.star) he
  rw [show 4 * mean 1 2 = 6 by norm_num [mean],
      show 4 * (mean 1 2^2 - gap 1 2^2) = 8 by norm_num [mean,gap]] at hw
  simp only [path_zero c hz,map_neg,map_mul,map_add,map_pow,conj_speed,conj_acceleration] at hw
  have hne : z ≠ conj z := by
    intro e
    have hh := congrArg im e
    simp only [conj_im] at hh
    exact hz (by linarith)
  rw [diag,clear_eqn hne]
  refine mul_eq_zero.mpr (Or.inr ?_)
  suffices reduced c z (conj z) (quotTwo k z) (quotOne k z) (conj (quotTwo k z))
      (conj (quotOne k z)) * k z * conj (k z) = 0 by
    simpa [hn] using this
  unfold reduced
  linear_combination hw

theorem no_cube_wave (hc : c ≠ 0) (hz : z.re ≠ 0) (hz' : z.im ≠ 0)
    (hk : AnalyticAt ℂ k z) (hn : k z ≠ 0)
    (he : ∀ᶠ x in 𝓝 z, TwoWave 1 2 (cubeMass c k x)) : False := by
  have hh : ∀ᶠ x in 𝓝 z, AnalyticAt ℂ k x ∧ k x ≠ 0 :=
    hk.eventually_analyticAt.and (hk.continuousAt.eventually_ne hn)
  have h₀ : ∀ᶠ x in 𝓝 z, x.im ≠ 0 := continuous_im.continuousAt.eventually_ne hz'
  refine no_cubic_diag hc hz hz' (u:=quotTwo k) (g:=quotOne k)
    (hk.deriv.deriv.div hk hn) (hk.deriv.div hk hn)
    (hh.mono fun _ h => quotient_rule h.1 h.2) ?_
  filter_upwards [hh,h₀,he] with x hx hx' h
  exact from_cube_mass hx.1 hx.2 hx' h

end Heat.Helmholtz.Hol.Cube
