module

public import Heat.Helmholtz.SingularChart

@[expose] public section

/-! Access to a nondegenerate chart in the rank-one case and the
consequence of fixing its normalized slope throughout that patch. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Singular

open Bivariate


variable {a b c d : Scalar} {μ ν ρ σ : ℝ} {x : Point} {B : Set Point}
    {N : Labels → Point} {A F G : Labels → ℝ} {p : Labels}

def Ready (B : Set Point) (a b c : Scalar) (μ ν ρ : ℝ) (x : Point) :=
  x ∈ B ∧ regular a c x ∧ ∃ N A F, PlaneProfile a b c μ ν ρ x 0 N A F ∧
    normal F (pair a b x) 0 ≠ 0

lemma access (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : pairRank B a b = 3) (hn : ¬ Constant B c) (ha : Active B a c)
    (hw : ∃ y ∈ B, wedge a b y 0 ≠ 0) :
    ∃ x, Ready B a b c μ ν ρ x := by
  have aa := Reg.eigen_analytic ho h.first
  have ab := Reg.eigen_analytic ho h.second
  have ac := Reg.eigen_analytic ho h.third
  have hg := generic_nonzero ho hc (f:=fun y => wedge a b y 0)
    (fun y hy => anaCoord (anaWedge (aa y hy) (ab y hy)) 0) hw
  have ht := generic_nonzero ho hc (f:=tangent a c)
    (fun y hy => anaTangent (aa y hy) (ac y hy)) ha
  obtain ⟨z,hz,hz',hz''⟩ := (hg.and ht).witness ⟨hw.choose,hw.choose_spec.1⟩
  have he : wedge a b z ≠ 0 := fun hh => hz' (by rw [hh]; rfl)
  have hp : RegularPlane a b 0 z :=
    ⟨⟨aa z hz,ab z hz,first_regular (wedge_first he)⟩,hz',
      (ho.eventually_mem hz).mono (rank_three_data hr).1⟩
  obtain ⟨N,A,he'⟩ := hp.normal
  have hs : PlaneSystem a b 0 z N A (diagonal μ ν) := by
    refine ⟨he',?_⟩
    filter_upwards [ho.mem_nhds hz] with y hy
    simp [diagonal,drift,pair,h.first.2 y hy,h.second.2 y hy]
  obtain ⟨F,hF,hf,hq⟩ := hs.mode (triple_basic h ho hz hs.reg)
    ((ho.eventually_mem hz).mono h.third.2)
  have hf' : PlaneProfile a b c μ ν ρ z 0 N A F := ⟨hs,hF,hf,hq⟩
  obtain ⟨x,hx,hx',hx'',hx'''⟩ := ((hf'.frequently_nonzero h ho hc hz hn).and_eventually
    ((ho.eventually_mem hz).and (((anaTangent (aa z hz) (ac z hz)).continuousAt.eventually_ne
      hz'').and hf'.near))).exists
  exact ⟨x,hx',hx'',N,A,F,hx''',hx⟩

lemma fixed_direction (h : PlaneSystem a b 0 x N A (diagonal μ ν))
    (hs : Chart N A (pair a b x)) (r : ℝ)
    (he : ∀ᶠ y in 𝓝 x, wedge a b y 1 = r * wedge a b y 0) :
    X hs.data.slope = 0 := by
  have ht : hs.data.slope = scalar _ (r/2) := by
    apply (Bivariate.eq_iff hs.tilt analyticAt_const).mpr
    apply h.toSubmersion.recover
    filter_upwards [h.near,he] with y hy hy'
    rw [tiltOf,hy.direction_eq,Pi.smul_apply,smul_eq_mul,hy',mul_left_comm,
      inv_mul_cancel₀ hy.pivot,mul_one]
  rw [ht]
  exact diff_scalar _ _

theorem fixed_span (hp : PlaneProfile a b c μ ν ρ x 0 N A F)
    (hF : normal F (pair a b x) 0 ≠ 0) (ha : regular a c x)
    (hd : μ ≠ ν) (he : ρ ≠ ν) (hs : Chart N A (pair a b x)) (hc : X hs.data.slope = 0)
    (hg : AnalyticAt ℝ G (pair a b x))
    (h' : ∀ᶠ q in 𝓝 (pair a b x), PlaneEquation 0 N A (diagonal μ ν) G σ q) :
    ∃ u v k t : ℝ, G =ᶠ[𝓝 (pair a b x)] fun q => u*q 0 + v*q 1 + k + t*F q := by
  obtain ⟨u,v,k,t,ht⟩ := (hs.of_profile hp.analytic hp.equation).span
    (hs.of_profile hg h') (second_unit hp.analytic hF) (y_ne hp ha) hd he hc
  exact ⟨u,v,k,t,Germ.coe_eq.mp (congrArg Subtype.val ht)⟩

theorem fixed_oriented (h : Triple B a b c μ ν ρ)
    (ho : IsOpen B) (hc : IsPreconnected B) (hr : pairRank B a b = 3)
    (hn : ¬ Constant B c) (ha : Active B a c)
    (hw : ∃ y ∈ B, wedge a b y 0 ≠ 0)
    (hz : ∀ y ∈ B, discriminant (wedge a b y) = 0)
    (r : ℝ) (he : ∀ y ∈ B, wedge a b y 1 = r * wedge a b y 0) :
    SimpleSpectrum B a b c μ ν ρ := by
  intro σ d
  refine ⟨?_,fun hs => hs.realize h ho⟩
  rintro ⟨hd,hz'⟩
  obtain ⟨x,hx,hac,N,A,F,hp,hF⟩ := access h ho hc hr hn ha hw
  have hs := chart hp.chart ((ho.eventually_mem hx).mono hz)
  have hf := fixed_direction hp.chart hs r ((ho.eventually_mem hx).mono he)
  obtain ⟨G,hG,hg,hg'⟩ := hp.chart.mode (c:=d)
    ⟨Reg.eigen_analytic ho hd x hx,(ho.eventually_mem hx).mono hz'⟩
    ((ho.eventually_mem hx).mono hd.2)
  obtain ⟨u,v,k,t,ht⟩ := fixed_span hp hF hac h.distinct.1 h.distinct.2.2.symm hs hf hG hg'
  apply supported_of_local h ho hc hx hp.chart.reg hn hd (u:=u) (v:=v) (k:=k) (t:=t)
  filter_upwards [hp.represents,hg,hp.chart.toSubmersion.pair_cont.eventually ht]
    with y hy hy' hy''
  rw [hy]
  exact hy'.trans hy''

end Singular

end Heat.Helmholtz.Fiber
