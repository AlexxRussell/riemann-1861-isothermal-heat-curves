module

public import Heat.Flows.TransProfiles

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

open Heat.Helmholtz.Fiber.Envelope
variable {l m : ℝ → ℝ}

/-- A single analytic profile works on all fibres in a connected domain.
This does not require the level sets of either coordinate to be connected. -/
theorem decompose (h : LineChart B a b A vertical W 0) (hc : IsPreconnected B)
    (hf : AnalyticOnNhd ℝ f B) (hb : basicOnArcs a b B f)
    (hl : basicOnArcs a b B (laplacian f)) :
    ∃ l m : ℝ → ℝ, AnalyticOnNhd ℝ l (a '' B) ∧ AnalyticOnNhd ℝ m (a '' B) ∧
      ∀ x ∈ B, f x = l (a x) + b x * m (a x) := by
  have hs (y) (hy : y ∈ B) := local_profiles h hy (hf _ hy) hb hl
  obtain ⟨l,hₗ,he⟩ := Heat.Helmholtz.Fiber.Envelope.glue h.dom hc (fun _ => projection h) (fun _ hy => (hs _ hy).1)
  obtain ⟨m,hₘ,hh⟩ := Heat.Helmholtz.Fiber.Envelope.glue h.dom hc (fun _ => projection h) (fun _ hy => (hs _ hy).2)
  refine ⟨l,m,hₗ,hₘ,fun y hy => ?_⟩
  rw [← he _ hy,← hh _ hy,offsetOf,sub_add_cancel]

theorem image (h : LineChart B a b A vertical W 0) (hc : IsPreconnected B) :
    IsOpen (pair a b '' B) ∧ IsPreconnected (pair a b '' B) :=
  ⟨labels_open h.dom (fun _ hy => (h.first _ hy).contDiffAt)
      (fun _ hy => (h.second _ hy).contDiffAt) h.reg,
    hc.image _ (fun _ hy => (pair_continuous (h.first _ hy).continuousAt
      (h.second _ hy).continuousAt).continuousWithinAt)⟩

theorem develop (h : LineChart B a b A vertical W 0) (hc : IsPreconnected B)
    (hi : IsOpen I) (he : Six.Pencil.Fits B a b E) (hu : solves B E I u) :
    ∃ L M, Good (a '' B) I L ∧ Good (a '' B) I M ∧
      Snapshot.Agrees B I u (pull a b (affine L M)) := by
  have hv (t) (ht : t ∈ I) := (hu.slice h.dom hi ht).includes he.lower
  choose! l m hl hm h₀ using fun t ht => decompose h hc (hv t ht).spatial.1
    (arcs_iff.mp (hv t ht).spatial.2) (arcs_iff.mp (hv t ht).lap.spatial.2)
  have ha : Snapshot.Agrees B I u (pull a b (affine l m)) := fun t ht _ hx => h₀ t ht _ hx
  have hg := smooth_section h.first h.second h.dom h.reg hi hu.1 ha
  obtain ⟨ho,hp⟩ := image h hc
  have hz (t) (ht : t ∈ I) (q) (hq : q ∈ pair a b '' B) :
      step e₂ (step e₂ (affine l m t)) q = 0 := by
    obtain ⟨y,hy,rfl⟩ := hq
    have hf := hg.spatial t ht _ (mem_image_of_mem _ hy)
    rw [← constraint hf]
    exact (h.eliminate hy hf.contDiffAt ((ha t ht).eventuallyEq_of_mem (h.dom.mem_nhds hy))
      (arcs_iff.mp (hv t ht).lap.spatial.2)).1
  obtain ⟨L,M,hL,hM,hw⟩ := affine_factor ho hp hi hg hz
  rw [fst_image] at hL hM
  exact ⟨L,M,hL,hM,fun t ht x hx => (ha t ht hx).trans (hw _ ht (mem_image_of_mem _ hx))⟩

end Transnormal
end Heat.Flows
