module

public import Heat.Helmholtz.EulerJet

@[expose] public section

/-! A holomorphic, nonvanishing inverse derivative cannot obey
the two-exponential identity on an open image patch. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


variable {k : ℂ → ℂ} {α β : ℝ} {z : ℂ}

lemma post_jet (hk : AnalyticAt ℂ k z) (hn : k z ≠ 0) (α β : ℝ) :
    Jet (fun t => k (moving α β z t))
      (-euler (mean α β) (gap α β) z (conj z) * quotOne k z * k z)
      ((euler (mean α β) (gap α β) z (conj z)^2 * quotTwo k z +
        accel (mean α β) (gap α β) z (conj z)*quotOne k z)*k z) := by
  have h : AnalyticAt ℂ k (moving α β z 0) := by simpa
  apply ((moving_jet α β z).post h).rename
  · rw [moving_zero]
    unfold quotOne
    field_simp
  rw [moving_zero]
  unfold quotOne quotTwo
  field_simp

lemma drift_eq (a b x y : ℂ) :
    drift a b x y = accel a b x y + 4*a*euler a b x y := by
  unfold drift euler accel
  ring

lemma conj_euler (α β : ℝ) (z : ℂ) :
    conj (euler (mean α β) (gap α β) z (conj z)) =
      euler (mean α β) (gap α β) (conj z) z := by
  simp [euler,mean,gap,map_ofNat]

lemma conj_accel (α β : ℝ) (z : ℂ) :
    conj (accel (mean α β) (gap α β) z (conj z)) =
      accel (mean α β) (gap α β) (conj z) z := by
  simp [accel,mean,gap,map_ofNat]

def mass (α β : ℝ) (k : ℂ → ℂ) (z : ℂ) (t : ℝ) :=
  k (moving α β z t) * conj (k (moving α β z t))

lemma from_mass (hk : AnalyticAt ℂ k z) (hn : k z ≠ 0) (he : TwoWave α β (mass α β k z)) :
    diagonal (mean α β) (gap α β) (quotTwo k) (quotOne k) z = 0 := by
  have h := post_jet hk hn α β
  have hw := wave_ode (h.mul h.star) he
  simp only [moving_zero,map_neg,map_mul,map_add,map_pow,conj_euler,conj_accel] at hw
  suffices diagonal (mean α β) (gap α β) (quotTwo k) (quotOne k) z * k z * conj (k z) = 0 by
    simpa [hn] using this
  unfold diagonal bilinear
  rw [drift_eq,drift_eq]
  linear_combination hw

lemma mean_ne (h : α + β ≠ 0) : mean α β ≠ 0 := by
  unfold mean
  exact div_ne_zero (by exact_mod_cast h) (by norm_num)

lemma gap_ne (h : α ≠ β) : gap α β ≠ 0 := by
  unfold gap
  exact div_ne_zero (by exact_mod_cast sub_ne_zero.mpr h) (by norm_num)

lemma mean_gap_ne (h : α ≠ 0) (k : β ≠ 0) : mean α β ^ 2 ≠ gap α β ^ 2 := by
  rw [← sub_ne_zero, show mean α β ^ 2 - gap α β ^ 2 = (α:ℂ)*β by unfold mean gap; ring]
  exact mul_ne_zero (by exact_mod_cast h) (by exact_mod_cast k)

theorem no_two_wave (hα : α ≠ 0) (hβ : β ≠ 0) (hs : α + β ≠ 0) (hd : α ≠ β)
    (hk : AnalyticAt ℂ k z) (hn : k z ≠ 0)
    (he : ∀ᶠ x in 𝓝 z, TwoWave α β (mass α β k x)) : False := by
  have hh : ∀ᶠ x in 𝓝 z, AnalyticAt ℂ k x ∧ k x ≠ 0 :=
    hk.eventually_analyticAt.and (hk.continuousAt.eventually_ne hn)
  exact no_diagonal (mean_ne hs) (gap_ne hd) (mean_gap_ne hα hβ)
    (u:=quotTwo k) (g:=quotOne k) (hk.deriv.deriv.div hk hn) (hk.deriv.div hk hn)
    (hh.mono fun _ h => quotient_rule h.1 h.2)
    ((hh.and he).mono fun _ h => from_mass h.1.1 h.1.2 h.2)

end Heat.Helmholtz.Hol
