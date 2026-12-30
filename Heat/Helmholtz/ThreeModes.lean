module

public import Heat.Helmholtz.RankOneUsable
public import Heat.Helmholtz.FixedNormal

@[expose] public section

/-! At every eigenvalue a moving singular normal permits at most two
independent completions modulo constants. The relation continues
to the entire connected domain. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Singular

open Bivariate


variable {a b c : Scalar} {μ ν ρ σ : ℝ} {x : Point} {B : Set Point}
    {N : Labels → Point} {A F : Labels → ℝ}

def Relation3 (B : Set Point) (g : Fin 3 → Scalar) (σ : ℝ) : Prop :=
  ∃ r : Fin 3 → ℝ, (∃ i, r i ≠ 0) ∧ ∃ k : ℝ, σ*k = 0 ∧
    ∀ y ∈ B, ∑ i, r i * g i y = k

lemma relation_at (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (h : PlaneSystem a b 0 x N A (diagonal μ ν))
    (hd : μ ≠ ν) (hs : Chart N A (pair a b x)) (hu : Usable hs.data)
    (g : Fin 3 → Scalar) (he : ∀ i, EigenOn B (g i) σ)
    (hz : ∀ i, ∀ y ∈ B, Z a b (g i) y = 0) : Relation3 B g σ := by
  have hh (i) : Basic (tangent a b) x (g i) :=
    ⟨Reg.eigen_analytic ho (he i) x hx,(ho.eventually_mem hx).mono (hz i)⟩
  choose F hF hf hp using fun i => h.mode (hh i) ((ho.eventually_mem hx).mono (he i).2)
  obtain ⟨r,hr,k,hk,hw⟩ := hs.relation hu hd F hF hp
  refine ⟨r,hr,k,hk,?_⟩
  have ha : AnalyticOnNhd ℝ (fun y => ∑ i, r i*g i y) B := fun y hy =>
    Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (Reg.eigen_analytic ho (he i) y hy)
  have hn : (fun y => ∑ i, r i*g i y) =ᶠ[𝓝 x] fun _ => k := by
    filter_upwards [h.toSubmersion.pair_cont.eventually hw,eventually_all.mpr hf] with y hy hy'
    simp only [hy',Function.comp_apply,hy]
  exact fun _ hy => ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx hn hy

lemma oriented (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : pairRank B a b = 3) (hn : ¬ Constant B c) (ha : Active B a c)
    (hw : ∃ y ∈ B, wedge a b y 0 ≠ 0)
    (hh : ∀ y ∈ B, discriminant (wedge a b y) = 0)
    (g : Fin 3 → Scalar) (he : ∀ i, EigenOn B (g i) σ)
    (hz : ∀ i, ∀ y ∈ B, Z a b (g i) y = 0) : Relation3 B g σ := by
  obtain ⟨x,hx,hac,N,A,F,hp,_⟩ := access h ho hc hr hn ha hw
  have hs := chart hp.chart ((ho.eventually_mem hx).mono hh)
  have hf := hs.usable (hs.of_profile hp.analytic hp.equation)
    (y_ne hp hac) h.distinct.2.2.symm
  have ht : ∃ᶠ y in 𝓝 x, ∃ hy : Chart N A (pair a b y), Usable hy.data :=
    fun h₀ => hf (hp.chart.toSubmersion.recover h₀)
  obtain ⟨y,⟨hy,hu⟩,hy',hy''⟩ := (ht.and_eventually ((ho.eventually_mem hx).and hp.chart.near)).exists
  exact relation_at ho hc hy' hy'' h.distinct.1 hy hu g he hz

theorem three_modes (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : pairRank B a b = 3) (hn : ¬ Constant B c)
    (ha : Active B a c) (hb : Active B b c)
    (hh : ∀ y ∈ B, discriminant (wedge a b y) = 0)
    (g : Fin 3 → Scalar) (he : ∀ i, EigenOn B (g i) σ)
    (hz : ∀ i, ∀ y ∈ B, Z a b (g i) y = 0) : Relation3 B g σ := by
  by_cases hw : ∃ x ∈ B, wedge a b x 0 ≠ 0
  · exact oriented h ho hc hr hn ha hw hh g he hz
  obtain ⟨hw',hh',_⟩ := reverse_access (Reg.eigen_analytic ho h.first)
    (Reg.eigen_analytic ho h.second) hr hh hw
  apply oriented (swapTriple h) ho hc ((pair_swap h ho hc).symm.trans hr) hn hb hw' hh' g he
  intro i y hy
  have ht : tangent b a y = -tangent a b y := (cross_anticomm _ _).symm
  rw [Z,ht,map_neg,show fderiv ℝ (g i) y (tangent a b y) = 0 from hz i y hy,neg_zero]

theorem all_three_modes (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : pairRank B a b = 3) (hn : ¬ Constant B c)
    (ha : Active B a c) (hb : Active B b c)
    (g : Fin 3 → Scalar) (he : ∀ i, EigenOn B (g i) σ)
    (hz : ∀ i, ∀ y ∈ B, Z a b (g i) y = 0) : Relation3 B g σ := by
  by_cases hw : ∃ x ∈ B, discriminant (wedge a b x) ≠ 0
  · exact (invertible_spectrum h ho hc hr hn hw).three_modes h g he hz
  push Not at hw
  exact three_modes h ho hc hr hn ha hb hw g he hz

end Singular

end Heat.Helmholtz.Fiber
