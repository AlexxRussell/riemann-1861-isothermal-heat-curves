module

public import Heat.Helmholtz.Necessary
public import Heat.Helmholtz.Sufficient
public import Heat.Flows.Glue

@[expose] public section

/-! A necessary and sufficient test for a real Helmholtz germ to extend
throughout a prescribed ball. The primary data are homogeneous polynomials
from the Taylor expansion at the centre. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {p x : Point} {μ R : ℝ} {P : Jets} {f g : Scalar}

theorem extends_iff (hP : HasFPowerSeriesAt f P p)
    (he : ∀ᶠ y in 𝓝 p, laplacian f y = μ * f y) :
    (∃ g, EigenOn (ball p R) g μ ∧ g =ᶠ[𝓝 p] f) ↔ Growth P R := by
  constructor
  · rintro ⟨g,hg,hh⟩
    exact necessary hg (hP.congr hh.symm)
  exact fun h => ⟨_,sufficient hP h he⟩

lemma lap_germ {U : Set Point} (ho : IsOpen U) (hp : p ∈ U) (h : EigenOn U f μ) :
    ∀ᶠ y in 𝓝 p, laplacian f y = μ * f y :=
  (ho.eventually_mem hp).mono h.2

lemma analytic_unique {B : Set Point} (ho : IsOpen B) (hc : IsPreconnected B)
    (hp : p ∈ B) (h : EigenOn B f μ) (k : EigenOn B g μ) (he : f =ᶠ[𝓝 p] g) :
    EqOn f g B :=
  (Reg.eigen_analytic ho h).eqOn_of_preconnected_of_eventuallyEq (Reg.eigen_analytic ho k)
    hc hp he

theorem unique_formula (hR : 0 < R) (hP : HasFPowerSeriesAt f P p)
    (hg : EigenOn (ball p R) g μ) (he : g =ᶠ[𝓝 p] f) :
    EqOn g (extension p P) (ball p R) := by
  have hG := hP.congr he.symm
  obtain ⟨h₁,h₂⟩ := sufficient hG (necessary hg hG) (lap_germ (open_ball _ _) (mem_ball hR) hg)
  exact analytic_unique (open_ball _ _) (preconnected_ball _ _) (mem_ball hR) hg h₁ h₂.symm

theorem expansion (hP : HasFPowerSeriesAt f P p) (h : EigenOn (ball p R) f μ)
    (hx : x ∈ ball p R) :
    HasSum (fun n => piece P n (x-p)) (f x) := by
  have hh : f x = P.sum (x-p) := by
    simpa [extension,neg_add_eq_sub] using unique_formula hx.1 hP h (EventuallyEq.refl _ _) hx
  rw [hh]
  exact (necessary h hP).values (by simpa [neg_add_eq_sub] using translated_mem hx)

def EntireGrowth (P : Jets) := ∀ R > 0, Growth P R

lemma all_radii {f : Scalar} : EigenOn univ f μ ↔ ∀ R > 0, EigenOn (ball p R) f μ := by
  constructor
  · intro h R _
    exact ⟨h.1.mono (subset_univ _),fun y _ => h.2 y (mem_univ _)⟩
  intro hh
  have hb (x : Point) : ∃ R > 0, x ∈ ball p R := by
    let d := (x 0-p 0)^2 + (x 1-p 1)^2 + (x 2-p 2)^2
    have hd : 0 ≤ d := by unfold d; positivity
    have hpos : 0 < √d+1 := by positivity
    refine ⟨√d+1,hpos,⟨hpos,?_⟩⟩
    change d < (√d+1)^2
    nlinarith [sq_sqrt hd,sqrt_nonneg d]
  constructor
  · intro x _
    obtain ⟨R,hR,hx⟩ := hb x
    exact ((hh R hR).1.contDiffAt ((open_ball _ _).mem_nhds hx)).contDiffWithinAt
  intro x _
  obtain ⟨R,hR,hx⟩ := hb x
  exact (hh R hR).2 _ hx

theorem entire_iff (hP : HasFPowerSeriesAt f P p)
    (he : ∀ᶠ y in 𝓝 p, laplacian f y = μ * f y) :
    (∃ g, EigenOn univ g μ ∧ g =ᶠ[𝓝 p] f) ↔ EntireGrowth P := by
  constructor
  · rintro ⟨g,hg,hh⟩ R hR
    exact (extends_iff hP he).mp ⟨g,(all_radii (p:=p)).mp hg R hR,hh⟩
  exact fun h => ⟨_,(all_radii (p:=p)).mpr fun R hR =>
    (sufficient hP (h R hR) he).1, extension_germ hP⟩

end Heat.Helmholtz.Taylor
