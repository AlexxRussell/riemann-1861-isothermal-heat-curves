module

public import Heat.Helmholtz.SingularPoint
public import Heat.Helmholtz.RankOneBound

@[expose] public section

/-! A nontrivial dependence on the second label guarantees nearby
points at which one of the characteristic equations solves the
second derivative. The statement is local and does not assume that
one fixed coefficient is nonzero everywhere. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Singular

open Bivariate


variable {p : Labels} {N : Labels → Point} {A : Labels → ℝ}
    {f : germs p} {μ ν ρ : ℝ}

def weight (N : Labels → Point) (A : Labels → ℝ) (z : Labels) :=
  step e₂ A z - tiltOf N z * step e₁ A z + A z * step e₁ (tiltOf N) z

namespace Chart

lemma near (h : Chart N A p) : ∀ᶠ q in 𝓝 p, Chart N A q := by
  filter_upwards [h.anaN.eventually_analyticAt,h.anaA.eventually_analyticAt,
    eventually_eventually_nhds.mpr h.shape] with q a b c
  exact ⟨a,b,c⟩

lemma coeff_zero (h : Chart N A p) (hz : ∀ᶠ q in 𝓝 p, weight N A q = 0) : h.data.coeff = 0 := by
  apply Subtype.ext
  exact (show weight N A =ᶠ[𝓝 p] (0 : Labels → ℝ) from hz).germ_eq

lemma slope_zero (h : Chart N A p) (hz : ∀ᶠ q in 𝓝 p, tiltOf N q = 0) : h.data.slope = 0 :=
  (zero_iff h.tilt).mpr hz

theorem usable (h : Chart N A p) (hf : Solution h.data μ ν ρ f)
    (hy : Y f ≠ 0) (hd : ρ ≠ ν) :
    ∃ᶠ q in 𝓝 p, ∃ hq : Chart N A q, Usable hq.data := by
  intro hn
  have hz : ∀ᶠ q in 𝓝 p, weight N A q = 0 := by
    filter_upwards [hn,h.near] with q hq hq'
    by_contra hw
    exact hq ⟨hq',.inl (Order.unit_of_ne hw)⟩
  have h₀ : ∀ᶠ q in 𝓝 p, tiltOf N q = 0 := by
    filter_upwards [hn,h.near,eventually_eventually_nhds.mpr hz] with q hq hq' he
    by_contra hw
    exact hq ⟨hq',.inr ⟨hq'.coeff_zero he,Order.unit_of_ne hw⟩⟩
  apply hy
  apply scalar_cancel (sub_ne_zero.mpr hd)
  have he := hf.characteristic
  rw [h.coeff_zero hz,h.slope_zero h₀] at he
  linear_combination -he

theorem relation (h : Chart N A p) (hu : Usable h.data) (hd : μ ≠ ν)
    (F : Fin 3 → Labels → ℝ) (ha : ∀ i, AnalyticAt ℝ (F i) p)
    (he : ∀ i, ∀ᶠ q in 𝓝 p, PlaneEquation 0 N A (diagonal μ ν) (F i) ρ q) :
    ∃ r : Fin 3 → ℝ, (∃ i, r i ≠ 0) ∧ ∃ k : ℝ, ρ*k = 0 ∧
      ∀ᶠ q in 𝓝 p, ∑ i, r i * F i q = k := by
  obtain ⟨r,hr,k,hk,hh⟩ := dependent (fun i => Bivariate.atPoint (ha i)) hd hu
    (fun i => h.of_profile (ha i) (he i))
  refine ⟨r,hr,k,hk,?_⟩
  have he' := (Order.coe_sum F ha r Finset.univ).symm.trans (congrArg Subtype.val hh)
  exact Germ.coe_eq.mp he'

end Chart

end Singular

end Heat.Helmholtz.Fiber
