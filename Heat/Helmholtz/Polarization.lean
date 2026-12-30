module

public import Heat.Helmholtz.CauchyLine
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-! A local identity in z and its complex conjugate can be tested
on independent arguments. Only the one-variable identity theorem is needed. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


variable {F : ℂ → ℂ → ℂ} {p : ℂ} {r : ℝ}

def firstRay (x y t : ℂ) := (x+y)/2 + t*I*((x-y)/2)

lemma ray_conj (x y : ℂ) (t : ℝ) :
    firstRay (conj y) (conj x) t = conj (firstRay x y t) := by
  simp [firstRay,map_ofNat]
  ring

lemma ray_bound {x y t : ℂ} (hx : dist x p < r/4) (hy : dist y p < r/4)
    (ht : ‖t‖ < 2) : dist (firstRay x y t) p < r := by
  rw [dist_eq_norm] at hx hy ⊢
  rw [show firstRay x y t - p = ((x-p)+(y-p))/2 + t*I*(((x-p)-(y-p))/2) by
    unfold firstRay; ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,norm_div,norm_div,Complex.norm_ofNat]
  have h₁ := norm_add_le (x-p) (y-p)
  have h₂ := norm_sub_le (x-p) (y-p)
  linarith [norm_nonneg (x-p),mul_le_mul_of_nonneg_right ht.le (norm_nonneg ((x-p)-(y-p)))]

def mirror (g : ℂ → ℂ) (z : ℂ) := conj (g (conj z))

lemma mirror_deriv {g : ℂ → ℂ} {z : ℂ} (hz : DifferentiableAt ℂ g (conj z)) :
    HasDerivAt (mirror g) (conj (deriv g (conj z))) z := by
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_conj.continuousAt.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change conj t ≠ conj z
    intro e
    exact ht (by simpa using congrArg (fun w : ℂ => conj w) e)
  rw [hasDerivAt_iff_tendsto_slope]
  have hh := continuous_conj.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope.mp hz.hasDerivAt).comp ht)
  exact hh.congr fun x => by simp [Function.comp_apply,slope_def_field,mirror]

lemma mirror_analytic {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (conj p)) :
    AnalyticAt ℂ (mirror g) p := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  filter_upwards [continuous_conj.continuousAt.eventually hg] with z hz
  exact (mirror_deriv hz).differentiableAt

lemma frequent_real_zero {f : ℂ → ℂ}
    (hf : ∀ x : ℝ, ‖(x:ℂ)‖ < 2 → f x = 0) : ∃ᶠ z in 𝓝[≠] (0:ℂ), f z = 0 := by
  have ht : Tendsto (ofReal : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  apply ht.frequently
  refine Eventually.frequently ?_
  exact (tendsto_nhdsWithin_iff.mp ht).1.eventually
    (Metric.ball_mem_nhds 0 (show (0:ℝ) < 2 by norm_num)) |>.mono fun x hx =>
      hf x (by simpa [Metric.mem_ball] using hx)

lemma polarize (hF : ∀ f g : ℂ → ℂ, ∀ t : ℂ, AnalyticAt ℂ f t → AnalyticAt ℂ g t →
      dist (f t) p < r → dist (g t) (conj p) < r → AnalyticAt ℂ (fun z => F (f z) (g z)) t)
    (hz : ∀ z, dist z p < r → F z (conj z) = 0)
    {x y : ℂ} (hx : dist x p < r/4) (hy : dist y p < r/4) :
    F x (conj y) = 0 := by
  let f := firstRay x y
  let g := firstRay (conj y) (conj x)
  have ha : AnalyticOnNhd ℂ (fun t => F (f t) (g t)) (Metric.ball 0 2) := by
    intro t ht
    have ht' : ‖t‖ < 2 := by simpa [Metric.mem_ball] using ht
    apply hF f g t (by unfold f firstRay; fun_prop) (by unfold g firstRay; fun_prop)
    · exact ray_bound hx hy ht'
    exact ray_bound (by simpa only [dist_conj_conj] using hy)
      (by simpa only [dist_conj_conj] using hx) ht'
  have he : ∃ᶠ t in 𝓝[≠] (0 : ℂ), F (f t) (g t) = 0 := by
    apply frequent_real_zero
    intro t ht
    change F (firstRay x y t) (firstRay _ _ t) = 0
    rw [ray_conj]
    exact hz _ (ray_bound hx hy ht)
  have he' := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0:ℂ) 2).isPreconnected (Metric.mem_ball_self (by norm_num)) he
  have aux (a b : ℂ) : firstRay a b (-I) = a := by
    rw [firstRay,neg_mul,I_mul_I]
    ring
  simpa only [f,g,aux,Pi.zero_apply] using
    he' (show -I ∈ Metric.ball (0:ℂ) 2 by simp [Metric.mem_ball])

end Heat.Helmholtz.Hol
