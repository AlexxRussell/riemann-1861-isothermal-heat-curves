module

public import Heat.Helmholtz.RankThreeAtlas

@[expose] public section

/-! An invertible Hessian at a single ordinary point forces a unique
nonconstant completion, even if the Hessian direction moves. Only a
harmonic completion admits an additive constant. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


open Bivariate

variable {a b c d : Scalar} {μ ν ρ σ : ℝ} {x : Point} {B : Set Point}
    {i : Fin 3} {N : Labels → Point} {A F : Labels → ℝ}

lemma disc_continuous (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    ContinuousAt (fun y => discriminant (wedge a b y)) x := by
  have he j := (anaCoord (anaWedge ha hb) j).continuousAt
  exact ((continuousAt_const.mul (he 0)).mul (he 2)).sub ((he 1).pow 2)

lemma PlaneProfile.nondegenerate (hp : PlaneProfile a b c μ ν ρ x i N A F)
    (hn : normal F (pair a b x) i ≠ 0) (hw : discriminant (wedge a b x) ≠ 0) :
    discriminant (normal F (pair a b x)) ≠ 0 := by
  rw [hp.equation.self_of_nhds.1,hp.chart.direction_eq,discriminant_smul,discriminant_smul]
  exact mul_ne_zero (pow_ne_zero _ hn)
    (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp.chart.pivot)) hw)

lemma PlaneProfile.span (hp : PlaneProfile a b c μ ν ρ x i N A F)
    (hn : normal F (pair a b x) i ≠ 0) (hw : discriminant (wedge a b x) ≠ 0)
    (hd : Basic (tangent a b) x d) (he : ∀ᶠ y in 𝓝 x, laplacian d y = σ*d y) :
    ∃ r s k t : ℝ, ∀ᶠ y in 𝓝 x, d y = r*a y + s*b y + k + t*c y := by
  obtain ⟨G,hG,hg,he'⟩ := hp.chart.mode hd he
  have h₀ : ∀ᶠ q in 𝓝 (pair a b x), ∃ t : ℝ, normal G q = t • normal F q := by
    filter_upwards [hp.equation,he',(normal_coord hp.analytic i).continuousAt.eventually_ne hn]
      with q ha hb hne
    refine ⟨normal G q i / normal F q i,?_⟩
    conv => rhs; rhs; rw [ha.1]
    rw [smul_smul,div_mul_cancel₀ _ hne]
    exact hb.1
  obtain ⟨r,s,k,t,ht⟩ := Bivariate.span hp.analytic hG (hp.nondegenerate hn hw) h₀
  refine ⟨r,s,k,t,?_⟩
  filter_upwards [hp.represents,hg,hp.chart.toSubmersion.pair_cont.eventually ht]
    with y hy hy' hy''
  rw [hy]
  exact hy'.trans hy''

theorem invertible_spectrum (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : pairRank B a b = 3) (hn : ¬ Constant B c)
    (hw : ∃ x ∈ B, discriminant (wedge a b x) ≠ 0)
    : SimpleSpectrum B a b c μ ν ρ := by
  intro σ d
  refine ⟨?_,fun hs => hs.realize h ho⟩
  rintro ⟨hd,hz⟩
  obtain ⟨p,hp,hp'⟩ := hw
  have hh := disc_continuous (Reg.eigen_analytic ho h.first p hp)
    (Reg.eigen_analytic ho h.second p hp)
  obtain ⟨U,_,_,hs,he⟩ := generic_plane h ho hc hr hn
  have hl : ∃ᶠ y in 𝓝 p, y ∈ U := mem_closure_iff_frequently.mp (hs hp)
  obtain ⟨x,hx,hx',hx''⟩ :=
    (hl.and_eventually ((ho.eventually_mem hp).and (hh.eventually_ne hp'))).exists
  obtain ⟨i,N,A,F,hF,hf⟩ := he x hx
  obtain ⟨r,s,k,t,ht⟩ := hF.span hf hx'' (d:=d)
    ⟨Reg.eigen_analytic ho hd x hx',(ho.eventually_mem hx').mono hz⟩
      ((ho.eventually_mem hx').mono hd.2)
  exact supported_of_local h ho hc hx' hF.chart.reg hn hd ht

theorem unique_completion (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : pairRank B a b = 3) (hn : ¬ Constant B c)
    (hw : ∃ x ∈ B, discriminant (wedge a b x) ≠ 0)
    (hd : EigenOn B d σ) (hv : ¬ Constant B d) (hμ : μ ≠ σ) (hν : ν ≠ σ)
    (hz : ∀ y ∈ B, Z a b d y = 0) : EquivalentModes B c d ρ σ := by
  exact ((invertible_spectrum h ho hc hr hn hw σ d).mp ⟨hd,hz⟩).equivalent hv hμ hν

theorem unique_third (h : Triple B a b c μ ν ρ) (h' : Triple B a b d μ ν σ)
    (ho : IsOpen B) (hc : IsPreconnected B) (hr : pairRank B a b = 3)
    (hn : ¬ Constant B c) (hn' : ¬ Constant B d)
    (hw : ∃ x ∈ B, discriminant (wedge a b x) ≠ 0) : EquivalentModes B c d ρ σ := by
  exact unique_completion h ho hc hr hn hw h'.third hn' h'.distinct.2.1 h'.distinct.2.2
    (fun _ hy => basic_third h' ho hy)

end Heat.Helmholtz.Fiber
