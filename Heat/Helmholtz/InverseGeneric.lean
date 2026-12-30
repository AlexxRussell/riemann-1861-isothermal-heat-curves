module

public import Heat.Helmholtz.InverseCurvature

@[expose] public section

/-! One invertible graph anywhere gives valid sheets on a single dense open subset of the original connected domain. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open Bivariate (step step_analytic step_second)
variable {p : Point} {a b c : Scalar} {F : Labels → ℝ}
  {B : Set Point} {μ ν σ : ℝ} {G : Fin 3 → germs p}


lemma GraphAt.curves (h : GraphAt a b c F p) (ha : AnalyticAt ℝ a p)
    (hb : AnalyticAt ℝ b p) (hr : regular a b p) : curvature a b c p ≠ 0 := by
  rw [curvature_eq ha hb h.1 h.2.1]
  have ht : Helmholtz.tangent a b p ≠ 0 := hr
  exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (dot_pos ht).ne') h.2.2) ht

lemma curvature_detects (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b)
    (hi : curvature a b c p ≠ 0) : GraphAt a b c F p := by
  refine ⟨hf,hg,fun h => hi ?_⟩
  rw [curvature_eq ha hb hf hg,h,mul_zero,zero_smul]

lemma graph_nonzero (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hx : p ∈ B) (hr : RankCase B a b c 3) (h : GraphAt a b c F p) :
    HasNonzero B (curvature a b c) := by
  obtain ⟨U,_,hs,hd,he⟩ := Symbol.deviation_nonzero ho hc ht hr
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  obtain ⟨y,hy,hh⟩ := ((mem_closure_iff_frequently.mp (hd hx)).and_eventually
    (h.near (ha _ hx) (hb _ hx))).exists
  exact ⟨y,hs hy,hh.curves (ha _ (hs hy)) (hb _ (hs hy)) (Symbol.deviation_ne_regular (he _ hy))⟩

def Patch (ho : IsOpen B) (ht : Triple B a b c μ ν σ) (p : Point) :=
  ∃ F, ∀ᶠ y in 𝓝 p, GraphAt a b c F y ∧ SheetAt ho ht F y

lemma Patch.near {ho : IsOpen B} {ht : Triple B a b c μ ν σ} (h : Patch ho ht p) :
    ∀ᶠ y in 𝓝 p, Patch ho ht y := by
  obtain ⟨F,h⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  exact ⟨F,hy⟩

lemma Patch.ordinary {ho : IsOpen B} {ht : Triple B a b c μ ν σ} (h : Patch ho ht p)
    (hx : p ∈ B) : Ordinary (input ho hx ht) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,s,hs,_⟩ := h.self_of_nhds.2
  exact ⟨s,hs⟩

theorem generic_of_curves (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ ν σ) (hr : RankCase B a b c 3)
    (h : HasNonzero B (curvature a b c)) : Generic B (Patch ho ht) := by
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have hd := Reg.eigen_analytic ho ht.third
  have hi := generic_nonzero ho hc (fun _ hx => ana_curvature (ha _ hx) (hb _ hx) (hd _ hx)) h
  have hg := Fiber.generic_plane ht ho hc ((active_rank ht ho hc hr.2.1.1).trans hr.2.2)
    hr.1.2.2
  apply Fiber.refine_dense ho ((Symbol.deviation_nonzero ho hc ht hr).and (hi.and hg))
    (fun _ hp => hp.near)
  rintro x hx ⟨hv,hi,_,_,_,F,hf,_⟩
  have hh := curvature_detects (ha _ hx) (hb _ hx) hf.analytic hf.represents hi
  apply ((open_seeds ho hx ht hv hh).and_eventually (eventually_eventually_nhds.mpr
    (hh.near (ha _ hx) (hb _ hx)))).mono
  exact fun _ hy => ⟨F,hy.2.and hy.1⟩

theorem generic_patch (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hx : p ∈ B) (hr : RankCase B a b c 3) (h : GraphAt a b c F p) :
    Generic B (Patch ho ht) :=
  generic_of_curves ho hc ht hr (graph_nonzero ho hc ht hx hr h)

end Heat.Helmholtz.Invertible
