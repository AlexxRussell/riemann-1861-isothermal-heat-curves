module

public import Heat.Helmholtz.UmbilicFrequent

@[expose] public section

/-! The moving Hessian hypothesis alone forces full null rank on a dense open set. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


open Bivariate (step step_analytic)
variable {a b c : Scalar} {p : Point} {F : Labels → ℝ} {v w : Labels}
  {μ ν σ : ℝ} {B : Set Point}

def MovingAt (a b c : Scalar) (p : Point) : Prop :=
  ∃ (F : Labels → ℝ) (v w : Labels), AnalyticAt ℝ F (pair a b p) ∧
    c =ᶠ[𝓝 p] F ∘ pair a b ∧ Symbol.Moving F v w (pair a b p)

lemma moving_near {y : Labels} (hf : AnalyticAt ℝ F y) (h : Symbol.Moving F v w y) :
    ∀ᶠ z in 𝓝 y, Symbol.Moving F v w z := by
  filter_upwards [eventually_eventually_nhds.mpr h.singular,
    (step_analytic (step_analytic hf v) v).continuousAt.eventually_ne h.nonzero,
    (h.analytic hf).fderiv.continuousAt.eventually_ne h.varies] with z hs he hv
  exact ⟨h.order,hs,he,hv⟩

def Seed (ho : IsOpen B) (ht : Triple B a b c μ ν σ) (p : Point) :=
  ∀ hx : p ∈ B, Conic.Intrinsic (Line.input ho hx ht)

lemma frequent_seed (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hd : Symbol.deviation a b p ≠ 0) (hw : wedge a b p ≠ 0) (hm : MovingAt a b c p) :
    ∃ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, Seed ho ht y := by
  obtain ⟨F,v,w,hf,hg,h⟩ := hm
  have ha := Reg.eigen_analytic ho ht.first _ hx
  have hb := Reg.eigen_analytic ho ht.second _ hx
  have hp := (Null.ana_pair ha hb).continuousAt
  have hn : AnalyticAt ℝ (Symbol.deviation a b) p :=
    anaCross (anaGram ha hb) (anaFirst ha hb)
  have he := (((hn.continuousAt.eventually_ne hd).and
    (hp.eventually hf.eventually_analyticAt)).and
    ((eventually_eventually_nhds.mpr hg).and (hp.eventually (moving_near hf h))))
  have hu := frequent ho hx ht (Symbol.deviation_ne_regular hd) hw hf hg h
  apply (hu.and_eventually (eventually_eventually_nhds.mpr he)).mono
  intro z hz
  filter_upwards [hz.1,hz.2] with y hu hy
  exact fun h₀ => Conic.moving_seed ho h₀ ht hy.1.1 hy.1.2 hy.2.1 hy.2.2 hu

lemma dense_implication {P Q : Point → Prop}
    (he : ∀ᶠ z in 𝓝 p, P z → ∃ᶠ y in 𝓝 z, ∀ᶠ t in 𝓝 y, Q t) :
    ∃ᶠ y in 𝓝 p, ∀ᶠ t in 𝓝 y, P t → Q t := by
  by_cases hp : ∃ᶠ z in 𝓝 p, P z
  · intro hz
    obtain ⟨z,hp,he,hz⟩ := (hp.and_eventually (he.and (eventually_eventually_nhds.mpr hz))).exists
    obtain ⟨y,hy,hn⟩ := ((he hp).and_eventually hz).exists
    exact hn (hy.mono fun _ h _ => h)
  have hn := not_frequently.mp hp
  exact ((eventually_eventually_nhds.mpr hn).mono fun _ h =>
    h.mono fun _ he hp => (he hp).elim).frequently

end Heat.Helmholtz.Umbilic
