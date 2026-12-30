module

public import Heat.Helmholtz.ChainCoverage

@[expose] public section

/-! Equality of the values at common endpoints suffices for unique global single-valued continuation. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

open Classical

def continued (U : Set Point) (o : Point) (P : Jets) (x : Point) : ℝ :=
  if h : ∃ S, Chain U o P x S then extension x h.choose x else 0

lemma Global.value (h : Global U o P) (hs : Chain U o P x S) :
    continued U o P x = extension x S x := by
  have he : ∃ S, Chain U o P x S := ⟨_,hs⟩
  rw [continued,dite_eq_left he]
  exact h.agrees _ _ _ he.choose_spec hs

lemma Global.germ (h : Global U o P) (hu : IsOpen U) (ho : o ∈ U) (hm : Mode o P μ)
    (hs : Chain U o P x S) : continued U o P =ᶠ[𝓝 x] extension x S := by
  obtain ⟨r,hr,hh⟩ := room hu (hs.inside ho)
  filter_upwards [(open_ball x r).eventually_mem (mem_ball hr)] with y hy
  obtain ⟨T,ht,he⟩ := h.exists_on.step hm hs (hh x (mem_ball hr)) hy
  exact (h.value ht).trans he.eq_of_nhds

lemma Global.eigen (h : Global U o P) (hu : IsOpen U) (hc : IsPreconnected U)
    (ho : o ∈ U) (hm : Mode o P μ) : EigenOn U (continued U o P) μ := by
  have hloc (x) (hx : x ∈ U) : AnalyticAt ℝ (continued U o P) x ∧
      laplacian (continued U o P) x = μ * continued U o P x := by
    obtain ⟨S,hs⟩ := h.exists_on.reach hu hc ho hm _ hx
    obtain ⟨g,hg,he⟩ := hs.mode hm
    have heq := (h.germ hu ho hm hs).trans (extension_germ hg)
    exact ⟨⟨S,hg.congr heq.symm⟩,by rw [Flows.lap_congr heq,he.self_of_nhds,heq.eq_of_nhds]⟩
  exact ⟨fun _ hx => (hloc _ hx).1.contDiffAt.contDiffWithinAt,fun _ hx => (hloc _ hx).2⟩

lemma Global.matches (h : Global U o P) (hu : IsOpen U) (ho : o ∈ U)
    (hf : HasFPowerSeriesAt f P o) (he : ∀ᶠ y in 𝓝 o, laplacian f y = μ*f y) :
    continued U o P =ᶠ[𝓝 o] f :=
  (h.germ hu ho (μ:=μ) ⟨f,hf,he⟩ .start).trans (extension_germ hf)

theorem global_iff (hu : IsOpen U) (hc : IsPreconnected U) (ho : o ∈ U)
    (hf : HasFPowerSeriesAt f P o) (he : ∀ᶠ y in 𝓝 o, laplacian f y = μ*f y) :
    (∃ g, EigenOn U g μ ∧ g =ᶠ[𝓝 o] f) ↔ Global U o P := by
  constructor
  · rintro ⟨g,hg,hm⟩
    exact of_global hg (hf.congr hm.symm)
  intro h
  exact ⟨_,h.eigen hu hc ho ⟨f,hf,he⟩,h.matches hu ho hf he⟩

end Heat.Helmholtz.Taylor
