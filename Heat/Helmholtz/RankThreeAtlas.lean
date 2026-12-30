module

public import Heat.Helmholtz.CompleteLinear
public import Heat.Helmholtz.PlaneProfile

@[expose] public section

/-! A dense ordinary locus for rank-three triples, with nonzero
Hessian, normalized analytic Gram plane and exact profile equations. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


structure PlaneProfile (a b c : Scalar) (μ ν ρ : ℝ) (x : Point) (i : Fin 3)
    (N : Labels → Point) (A F : Labels → ℝ) : Prop where
  chart : PlaneSystem a b i x N A (diagonal μ ν)
  analytic : AnalyticAt ℝ F (pair a b x)
  represents : c =ᶠ[𝓝 x] F ∘ pair a b
  equation : ∀ᶠ q in 𝓝 (pair a b x), PlaneEquation i N A (diagonal μ ν) F ρ q

def PlaneAtlas (a b c : Scalar) (μ ν ρ : ℝ) (x : Point) : Prop :=
  ∃ i N A F, PlaneProfile a b c μ ν ρ x i N A F ∧ normal F (pair a b x) i ≠ 0

variable {a b c : Scalar} {μ ν ρ : ℝ} {x : Point} {B : Set Point}
    {i : Fin 3} {N : Labels → Point} {A F : Labels → ℝ}

lemma refine_dense {P Q : Point → Prop} (ho : IsOpen B) (h : Generic B P)
    (hQ : ∀ x, Q x → ∀ᶠ y in 𝓝 x, Q y)
    (hf : ∀ x ∈ B, P x → ∃ᶠ y in 𝓝 x, Q y) : Generic B Q := by
  obtain ⟨U,_,hs,hd,hp⟩ := h
  let V := {x | x ∈ B ∧ Q x}
  have hv : IsOpen V := isOpen_iff_mem_nhds.mpr fun y hy =>
    (ho.eventually_mem hy.1).and (hQ y hy.2)
  refine ⟨V,hv,fun _ hy => hy.1,hd.trans (closure_minimal ?_ isClosed_closure),
    fun _ hy => hy.2⟩
  intro x hx
  rw [mem_closure_iff_frequently]
  exact ((hf x (hs hx) (hp x hx)).and_eventually
    (ho.eventually_mem (hs hx))).mono fun _ h => ⟨h.2,h.1⟩

lemma rank_three_data (hr : pairRank B a b = 3) :
    (∀ y ∈ B, volume a b y = 0) ∧ HasNonzero B (wedge a b) := by
  unfold pairRank at hr
  split_ifs at hr with hv hw hf <;> first | contradiction | exact ⟨zero_on hv,hw⟩

lemma regular_plane (ho : IsOpen B) (ha : EigenOn B a μ)
    (hb : EigenOn B b ν) (hr : pairRank B a b = 3) (hx : x ∈ B)
    (hw : wedge a b x ≠ 0) : ∃ i, RegularPlane a b i x := by
  obtain ⟨i,hi⟩ : ∃ i, wedge a b x i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  exact ⟨i,⟨Reg.eigen_analytic ho ha x hx,Reg.eigen_analytic ho hb x hx,
    first_regular (wedge_first hw)⟩,hi,(ho.eventually_mem hx).mono (rank_three_data hr).1⟩

lemma plane_system (ho : IsOpen B) (ha : EigenOn B a μ) (hb : EigenOn B b ν)
    (hr : pairRank B a b = 3) (hx : x ∈ B) (hw : wedge a b x ≠ 0) :
    ∃ i N A, PlaneSystem a b i x N A (diagonal μ ν) := by
  obtain ⟨i,hi⟩ := regular_plane ho ha hb hr hx hw
  obtain ⟨N,A,h⟩ := hi.normal
  refine ⟨i,N,A,h,?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy
  simp [diagonal,drift,pair,ha.2 y hy,hb.2 y hy]

namespace PlaneProfile

lemma near (h : PlaneProfile a b c μ ν ρ x i N A F) :
    ∀ᶠ y in 𝓝 x, PlaneProfile a b c μ ν ρ y i N A F := by
  have ht := h.chart.toSubmersion.pair_cont
  filter_upwards [h.chart.near,ht.eventually h.analytic.eventually_analyticAt,
    eventually_eventually_nhds.mpr h.represents,
    ht.eventually (eventually_eventually_nhds.mpr h.equation)] with y a b c d
  exact ⟨a,b,c,d⟩

lemma frequently_nonzero (h : PlaneProfile a b c μ ν ρ x i N A F)
    (ht : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hn : ¬ Constant B c) : ∃ᶠ y in 𝓝 x, normal F (pair a b y) i ≠ 0 := by
  intro he
  have hh : ∀ᶠ q in 𝓝 (pair a b x), normal F q = 0 := by
    apply h.chart.toSubmersion.recover
    filter_upwards [h.near,he] with y hy hy'
    rw [hy.equation.self_of_nhds.1,not_not.mp hy',zero_smul]
  obtain ⟨r,s,k,hk⟩ := Bivariate.flat h.analytic hh
  apply no_affine ht ho hc hx h.chart.reg hn r s k
  filter_upwards [h.represents,h.chart.toSubmersion.pair_cont.eventually hk] with y hy hy'
  exact hy.trans hy'

end PlaneProfile

lemma PlaneAtlas.near (h : PlaneAtlas a b c μ ν ρ x) :
    ∀ᶠ y in 𝓝 x, PlaneAtlas a b c μ ν ρ y := by
  obtain ⟨i,N,A,F,h,hn⟩ := h
  filter_upwards [h.near,h.chart.toSubmersion.pair_cont.eventually
    ((Bivariate.normal_coord h.analytic i).continuousAt.eventually_ne hn)] with y hy hy'
  exact ⟨i,N,A,F,hy,hy'⟩

theorem generic_plane (ht : Triple B a b c μ ν ρ) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : pairRank B a b = 3) (hn : ¬ Constant B c) :
    Generic B (PlaneAtlas a b c μ ν ρ) := by
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have hw := generic_nonzero ho hc (f:=wedge a b)
    (fun y hy => anaWedge (ha y hy) (hb y hy)) (rank_three_data hr).2
  apply refine_dense ho hw (fun _ h => h.near)
  intro x hx hx'
  obtain ⟨i,N,A,h⟩ := plane_system ho ht.first ht.second hr hx hx'
  obtain ⟨F,hF,hf,he⟩ := h.mode (triple_basic ht ho hx h.reg)
    ((ho.eventually_mem hx).mono ht.third.2)
  have hp : PlaneProfile a b c μ ν ρ x i N A F := ⟨h,hF,hf,he⟩
  exact ((hp.frequently_nonzero ht ho hc hx hn).and_eventually hp.near).mono
    fun _ hy => ⟨i,N,A,F,hy.2,hy.1⟩

end Heat.Helmholtz.Fiber
