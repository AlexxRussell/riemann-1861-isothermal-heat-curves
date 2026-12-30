module

public import Heat.Helmholtz.ChainSingle

@[expose] public section

/-! An exact continuation test for a marked spatial triple on any connected open domain. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

variable {A D E : Scalar}

def Extends (U : Set Point) (o : Point) (a b c : Scalar) (μ ν σ : ℝ) :=
  ∃ A D E, Triple U A D E μ ν σ ∧ Matches o a b c A D E

def DomainTest (U : Set Point) (o : Point) (P Q T : Jets) :=
  Global U o P ∧ Global U o Q ∧ Global U o T ∧
  ∀ x ∈ U, 0 < minors (continued U o P) (continued U o Q) (continued U o T) x

lemma triple_from_minors (hu : IsOpen U) (hc : IsPreconnected U) (ho : o ∈ U)
    (hb : IsOpen B) (hp : o ∈ B) (h : Triple B a b c μ ν σ)
    (ha : EigenOn U A μ) (hd : EigenOn U D ν) (he : EigenOn U E σ)
    (hm : Matches o a b c A D E)
    (hz : ∀ x ∈ U, 0 < minors A D E x) : Triple U A D E μ ν σ := by
  refine ⟨h.distinct,ha,hd,he,?_⟩
  have ht : tripleDet A D E =ᶠ[𝓝 o] 0 := by
    filter_upwards [hb.eventually_mem hp,eventually_eventually_nhds.mpr hm.1,
      eventually_eventually_nhds.mpr hm.2.1,eventually_eventually_nhds.mpr hm.2.2]
      with x hx m₁ m₂ m₃
    exact det_zero ((plane_congr m₁ m₂ m₃).mpr (h.rank x hx))
  intro x hx
  exact plane_iff.mpr ⟨(analytic_det hu ha hd he).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc ho ht hx,hz x hx⟩

lemma continued_at (hu : IsOpen U) (hc : IsPreconnected U) (ho : o ∈ U)
    (hf : EigenOn U f μ) (hp : HasFPowerSeriesAt f P o) :
    Global U o P ∧ ∀ x ∈ U, f =ᶠ[𝓝 x] continued U o P := by
  have h := of_global hf hp
  have hh := lap_germ hu ho hf
  have he := analytic_unique hu hc ho hf (h.eigen hu hc ho ⟨_,hp,hh⟩) (h.matches hu ho hp hh).symm
  exact ⟨h,fun x hx => he.eventuallyEq_of_mem (hu.mem_nhds hx)⟩

theorem domain_iff (hu : IsOpen U) (hc : IsPreconnected U) (ho : o ∈ U)
    (hb : IsOpen B) (hp : o ∈ B) (h : Triple B a b c μ ν σ)
    (ha : HasFPowerSeriesAt a P o) (hd : HasFPowerSeriesAt b Q o) (he : HasFPowerSeriesAt c T o) :
    Extends U o a b c μ ν σ ↔ DomainTest U o P Q T := by
  constructor
  · rintro ⟨A,D,E,ht,m₁,m₂,m₃⟩
    obtain ⟨h₁,e₁⟩ := continued_at hu hc ho ht.first (ha.congr m₁.symm)
    obtain ⟨h₂,e₂⟩ := continued_at hu hc ho ht.second (hd.congr m₂.symm)
    obtain ⟨h₃,e₃⟩ := continued_at hu hc ho ht.third (he.congr m₃.symm)
    refine ⟨h₁,h₂,h₃,fun x hx => ?_⟩
    exact (plane_iff.mp ((plane_congr (e₁ x hx) (e₂ x hx) (e₃ x hx)).mp (ht.rank x hx))).2
  rintro ⟨h₁,h₂,h₃,hz⟩
  have e₁ := lap_germ hb hp h.first
  have e₂ := lap_germ hb hp h.second
  have e₃ := lap_germ hb hp h.third
  have hm : Matches o a b c (continued U o P) (continued U o Q) (continued U o T) :=
    ⟨h₁.matches hu ho ha e₁,h₂.matches hu ho hd e₂,h₃.matches hu ho he e₃⟩
  exact ⟨_,_,_,triple_from_minors hu hc ho hb hp h (h₁.eigen hu hc ho ⟨a,ha,e₁⟩)
    (h₂.eigen hu hc ho ⟨b,hd,e₂⟩) (h₃.eigen hu hc ho ⟨c,he,e₃⟩) hm hz,hm⟩

end Heat.Helmholtz.Taylor
