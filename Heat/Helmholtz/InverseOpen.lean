module

public import Heat.Helmholtz.InverseStable

@[expose] public section

/-! Valid sheets persist on a dense open part of every invertible chart. -/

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


def GraphAt (a b c : Scalar) (F : Labels → ℝ) (p : Point) :=
  AnalyticAt ℝ F (pair a b p) ∧ c =ᶠ[𝓝 p] F ∘ pair a b ∧ Null.detH F (pair a b p) ≠ 0

lemma GraphAt.near (h : GraphAt a b c F p) (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    ∀ᶠ y in 𝓝 p, GraphAt a b c F y := by
  have hp := (Null.ana_pair ha hb).continuousAt
  exact (hp.eventually h.1.eventually_analyticAt).and
    ((eventually_eventually_nhds.mpr h.2.1).and
      (hp.eventually ((ana_detH h.1).continuousAt.eventually_ne h.2.2)))

lemma GraphAt.nonzero (h : GraphAt a b c F p) (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hd : Symbol.deviation a b p ≠ 0) :
    (bend (coeff ha hb (step_analytic h.1 e₁))
      (coeff ha hb (step_analytic h.1 e₂))).map (read p) ≠ 0 := by
  obtain ⟨u,_,k,_,hn,hv,he⟩ := Symbol.detect_invertible ha hb h.1 h.2.2 hd
  have hq := of_graph ha hb h.1 h.2.1 hv he
  apply ref_regular (isotropic_ray hn)
  rw [wr,first_ray,first_ray,second_ray,second_ray,mul_comm (Line.square _ _ _)]
  exact hq.symb

def SheetAt (ho : IsOpen B) (ht : Triple B a b c μ ν σ) (F : Labels → ℝ) (p : Point) :=
  ∃ hx : p ∈ B, ∃ s : Sheet (input ho hx ht), Valid s ∧ s.det = Null.detH F (pair a b p)
    ∧ Two ho hx ht s

theorem open_seeds (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hd : Symbol.deviation a b p ≠ 0) (h : GraphAt a b c F p) :
    ∃ᶠ y in 𝓝 p, ∀ᶠ t in 𝓝 y, SheetAt ho ht F t := by
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have hv : AnalyticAt ℝ (Symbol.deviation a b) p :=
    anaCross (anaGram (ha _ hx) (hb _ hx)) (anaFirst (ha _ hx) (hb _ hx))
  have hh := (ho.eventually_mem hx).and
    ((hv.continuousAt.eventually_ne hd).and (h.near (ha _ hx) (hb _ hx)))
  have hi : Dense {x | Clear (Helmholtz.tangent a b) (step e₁ F ∘ pair a b)
      (step e₂ F ∘ pair a b) x} := dense_of_mem_residual (clear _ _ _)
  apply ((mem_closure_iff_frequently.mp (hi p)).and_eventually
    (eventually_eventually_nhds.mpr hh)).mono
  rintro y ⟨hy,he⟩
  obtain ⟨hm,_,hf⟩ := he.self_of_nhds
  have hp := Null.ana_pair (ha _ hm) (hb _ hm)
  have hz := hy (anaTangent (ha _ hm) (hb _ hm)) ((step_analytic hf.1 e₁).comp hp)
    ((step_analytic hf.1 e₂).comp hp)
  filter_upwards [hz,he] with t ht' hh
  obtain ⟨hm,hd,hg⟩ := hh
  have hr := ht' (Symbol.deviation_ne_regular hd) _ _ (hg.nonzero (ha _ hm) (hb _ hm) hd)
  obtain ⟨s,hs,he⟩ := valid_graph ho hm ht hd hg.1 hg.2.1 hg.2.2 hr
  exact ⟨hm,s,hs,he,hs.two ho hm ht⟩

end Heat.Helmholtz.Invertible
