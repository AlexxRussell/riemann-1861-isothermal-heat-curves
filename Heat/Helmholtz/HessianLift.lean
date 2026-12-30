module

public import Heat.Helmholtz.HessianWedge

@[expose] public section

/-! Transfer the global Gram restrictions to the true label-space Hessian of any graph profile. -/

noncomputable section
namespace Heat.Helmholtz.Branch
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Bivariate (step step_analytic step_second normal_steps normal_coord discriminant)
open Fiber (PlaneProfile PlaneAtlas)
open Heat.Helmholtz.Invertible (GraphAt Patch)

variable {p : Point} {a b c : Scalar} {F A : Labels → ℝ} {v w z : Labels}
  {B : Set Point} {μ ν σ : ℝ} {N : Labels → Point} {i : Fin 3}


lemma lift (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hs : Fiber.PlaneSystem a b i p N A (Fiber.diagonal μ ν))
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b) :
    PlaneProfile a b c μ ν σ p i N A F := by
  refine ⟨hs,hf,hg,(hs.equivalence hf).mp ?_⟩
  filter_upwards [ho.eventually_mem hx,eventually_eventually_nhds.mpr hg] with y hy he
  rw [← lap_congr he,ht.third.2 y hy,he.self_of_nhds]
  rfl

lemma multiple (hp : PlaneProfile a b c μ ν σ p i N A F) :
    ∃ r : ℝ, normal F (pair a b p) = r • wedge a b p := by
  have he := hp.equation.self_of_nhds.1
  rw [hp.chart.direction_eq,smul_smul] at he
  exact ⟨_,he⟩

lemma normal_plane (hp : PlaneProfile a b c μ ν σ p i N A F)
    (ho : IsOpen B) (hx : p ∈ B) {P : Point}
    (h : ∀ y ∈ B, ∃ r : ℝ, wedge a b y = r • P) :
    ∀ᶠ z in 𝓝 (pair a b p), ∃ r : ℝ, normal F z = r • P := by
  apply hp.chart.toSubmersion.recover
  filter_upwards [hp.near,ho.eventually_mem hx] with y hy hB
  obtain ⟨r,hr⟩ := multiple hy
  obtain ⟨s,hs⟩ := h y hB
  rw [hs,smul_smul] at hr
  exact ⟨_,hr⟩

lemma touching {P : Point → Prop} (ht : Triple B a b c μ ν σ) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : RankCase B a b c 3) (hx : p ∈ B)
    (he : ∀ᶠ y in 𝓝 p, P y) :
    ∃ y ∈ B, P y ∧ ∃ i N A, Fiber.PlaneSystem a b i y N A (Fiber.diagonal μ ν) := by
  have gr := (active_rank ht ho hc hr.2.1.1).trans hr.2.2
  obtain ⟨U,_,hs,hd,hg⟩ := Fiber.generic_plane ht ho hc gr hr.1.2.2
  obtain ⟨y,hy,h⟩ := ((mem_closure_iff_frequently.mp (hd hx)).and_eventually he).exists
  obtain ⟨i,N,A,F,hp,_⟩ := hg y hy
  exact ⟨y,hs hy,h,i,N,A,hp.chart⟩

end Heat.Helmholtz.Branch
