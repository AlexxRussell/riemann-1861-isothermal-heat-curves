module

public import Heat.Helmholtz.CubicCritical

@[expose] public section

/-! Continuing first one row and then one column reaches a
stationary pair where the nonzero constant term is the only term left. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


variable {p q c s : ℂ} {u g v h : ℂ → ℂ}

lemma impossible_station (hs : s ≠ 0) (a b d e : ℂ) :
    eqn (-(s^2)) (-s) s a b d e ≠ 0 := by
  have hh : eqn (-(s^2)) (-s) s a b d e = -64*s^3 := by
    unfold eqn aa cc dd
    ring
  rw [hh]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs)

theorem no_system (e : System (-(s^2)) p q u g v h)
    (hs : s ≠ 0) (hp : p ≠ s) (hp' : p ≠ -s) (hq : q ≠ s) (hq' : q ≠ -s) : False := by
  have hf : System (-((-s)^2)) q p v h u g := by simpa only [neg_sq] using e.flip
  obtain ⟨U,G,hU⟩ := (e.clear hs hp hp' hq hq').evaluate
  obtain ⟨V,H,hV⟩ := (hf.clear (neg_ne_zero.mpr hs) hq' (by simpa) hp' (by simpa)).evaluate
  apply impossible_station hs V H U G
  apply hV
  filter_upwards [e.rows] with y hy
  rw [swap,hU _ _ _ _ hy,neg_zero]

def diag (c : ℂ) (u g : ℂ → ℂ) (z : ℂ) :=
  eqn c z (conj z) (u z) (g z) (conj (u z)) (conj (g z))

lemma conjugate_nhds (p : ℂ) : Tendsto (conj : ℂ → ℂ) (𝓝 (conj p)) (𝓝 p) := by
  simpa using continuous_conj.tendsto (conj p)

lemma from_diagonal (hu : AnalyticAt ℂ u p) (hg : AnalyticAt ℂ g p)
    (hh : ∀ᶠ x in 𝓝 p, u x = deriv g x + g x ^ 2)
    (hd : ∀ᶠ z in 𝓝 p, diag c u g z = 0) :
    System c p (conj p) u g (mirror u) (mirror g) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    (hu.eventually_analyticAt.and (hg.eventually_analyticAt.and hd))
  let F := fun x y => eqn c x y (u x) (g x) (mirror u y) (mirror g y)
  have hf (f k : ℂ → ℂ) (t : ℂ) (af : AnalyticAt ℂ f t) (ak : AnalyticAt ℂ k t)
      (hf : dist (f t) p < r) (hk : dist (k t) (conj p) < r) :
      AnalyticAt ℂ (fun z => F (f z) (k z)) t := by
    obtain ⟨a,b,_⟩ := he hf
    obtain ⟨a₁,b₁,_⟩ := he (y := conj (k t)) (by rw [← dist_conj_conj,conj_conj]; exact hk)
    have a' : AnalyticAt ℂ (fun z => u (f z)) t := a.comp af
    have b' : AnalyticAt ℂ (fun z => g (f z)) t := b.comp af
    have c' : AnalyticAt ℂ (fun z => mirror u (k z)) t := (mirror_analytic a₁).comp ak
    have d' : AnalyticAt ℂ (fun z => mirror g (k z)) t := (mirror_analytic b₁).comp ak
    unfold F eqn aa cc dd
    fun_prop
  have hz (z : ℂ) (h : dist z p < r) : F z (conj z) = 0 := by
    simpa only [F,mirror,conj_conj,diag] using (he h).2.2
  have hn : ∀ᶠ x in 𝓝 p, dist x p < r/4 := Metric.ball_mem_nhds p (by positivity)
  have hy := (conjugate_nhds p).eventually hn
  have hxy (x y : ℂ) (h₁ : dist x p < r/4) (h₂ : dist (conj y) p < r/4) : F x y = 0 := by
    simpa only [conj_conj] using polarize hf hz h₁ h₂
  refine ⟨hg,mirror_analytic (by simpa),hh,?_,?_,?_⟩
  · filter_upwards [(conjugate_nhds p).eventually (hh.and hg.eventually_analyticAt)] with y hy'
    rw [(mirror_deriv hy'.2.differentiableAt).deriv]
    simp only [mirror,hy'.1,map_add,map_pow]
  · exact hy.mono fun _ h₂ => hn.mono fun _ h₁ => hxy _ _ h₁ h₂
  exact hn.mono fun _ h₁ => hy.mono fun _ h₂ => hxy _ _ h₁ h₂

lemma complex_root (k : ℝ) : ∃ z : ℂ, -(z^2) = k := by
  rcases le_total 0 k with h | h
  · refine ⟨((Real.sqrt k:ℝ):ℂ)*I,?_⟩
    rw [mul_pow,I_sq,← ofReal_pow,Real.sq_sqrt h]
    ring
  refine ⟨(Real.sqrt (-k):ℝ),?_⟩
  rw [← ofReal_pow,Real.sq_sqrt (by linarith : 0 ≤ -k),ofReal_neg,neg_neg]

theorem no_cubic_diag {k : ℝ} (hk : k ≠ 0) (hp : p.re ≠ 0) (hp' : p.im ≠ 0)
    (hu : AnalyticAt ℂ u p) (hg : AnalyticAt ℂ g p)
    (hh : ∀ᶠ x in 𝓝 p, u x = deriv g x + g x ^ 2)
    (hd : ∀ᶠ z in 𝓝 p, diag k u g z = 0) : False := by
  obtain ⟨s,hs⟩ := complex_root k
  rw [← hs] at hd
  have hs' : s ≠ 0 := by
    intro e
    exact hk (by simpa [e,eq_comm] using hs)
  have aux (x : ℂ) (h₁ : x.re ≠ 0) (h₂ : x.im ≠ 0) : x ≠ s ∧ x ≠ -s := by
    have hn : -(x^2) ≠ k := by
      intro he
      have hi := congrArg im he
      have hz : 2*x.re*x.im = 0 := by
        simp only [neg_im,sq,mul_im,ofReal_im] at hi
        linarith
      exact (mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂) hz
    exact ⟨fun e => hn (by rw [e,hs]),fun e => hn (by rw [e,neg_sq,hs])⟩
  obtain ⟨a,b⟩ := aux p hp hp'
  obtain ⟨d,e⟩ := aux (conj p) (by simpa) (by simpa)
  exact no_system (from_diagonal hu hg hh hd) hs' a b d e

end Heat.Helmholtz.Hol.Cube
