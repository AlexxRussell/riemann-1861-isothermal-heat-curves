module

public import Heat.Flows.SplitDifferentiation
public import Heat.Flows.SixCore

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {B : Set Point} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {I : Set ℝ} {u : ℝ → Scalar} {E : Point → Point → Prop} {F : Profile}
open FiniteHeat


lemma pair_analytic (h : Model a b r s d A) : AnalyticOnNhd ℝ (pair a b) B := by
  intro x _
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact h.first.analytic x
  exact h.second.analytic x

lemma smooth_section (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B) (ho : IsOpen B)
    (hr : ∀ p ∈ B, regular a b p) (hi : IsOpen I)
    (hw : ClassicalOn B I u) (he : Snapshot.Agrees B I u (pull a b F)) :
    Good (pair a b '' B) I F := by
  refine ⟨fun t ht => analytic_profile ho ha hb hr (hw.spatial_analytic ho hi t ht)
    (fun _ hx => he t ht hx),?_⟩
  rintro t ht _ ⟨x,hx,rfl⟩
  obtain ⟨σ,hσ,hc,hs⟩ := analytic_section (ha x hx) (hb x hx) (hr x hx)
  have hp : σ (pair a b x) ∈ B := hσ.symm ▸ hx
  have hσ' : ContDiffAt ℝ ∞ (fun p : ℝ × Labels => (p.1,σ p.2)) (t,pair a b x) :=
    contDiffAt_fst.prodMk (hc.contDiffAt.comp (t,pair a b x) contDiffAt_snd)
  apply ((hw.smooth_at ho hi ht hp).comp (t,pair a b x) hσ').congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (hi.mem_nhds ht),
    continuousAt_snd.eventually (hc.continuousAt.eventually (ho.mem_nhds hp)),
    continuousAt_snd.eventually hs] with p ht' hx' hs'
  change F p.1 p.2 = u p.1 (σ p.2)
  rw [he p.1 ht' hx',pull,Function.comp_apply,hs']

lemma smooth_pullback (h : Model a b r s d A) (ho : IsOpen B)
    (hr : ∀ p ∈ B, regular a b p) (hi : IsOpen I)
    (hw : ClassicalOn B I u) (he : Snapshot.Agrees B I u (pull a b F)) :
    Good (pair a b '' B) I F :=
  smooth_section (fun x _ => h.first.analytic x) (fun x _ => h.second.analytic x)
    ho hr hi hw he

/-- Exact reduction on the actual open image for every intermediate
choice between local arcs and full fibres. -/
theorem reduction (h : Model a b r s d A) (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ p ∈ B, regular a b p) (hv : ∀ p ∈ B, globalRank a b B p = 2)
    (he : Six.Pencil.Fits B a b E) (hi : IsOpen I) :
    solves B E I u ↔ ∃ F, Good (pair a b '' B) I F ∧
      Equations (pair a b '' B) I r s d A F ∧ Snapshot.Agrees B I u (pull a b F) := by
  constructor
  · intro hu
    obtain ⟨F,hF,_,hu'⟩ := (h.classical_reduction ho hc hi hr hv hu.1).mp
      (fun t ht => arcs_iff.mp (fun x hx y hy hxy => hu.2 t ht x hx y hy (he.lower x hx y hy hxy)))
    have hh : Snapshot.Agrees B I u (pull a b F) := fun t ht _ hx => hu' t ht _ hx
    exact ⟨F,smooth_pullback h ho hr hi hu.1 hh,hF,hh⟩
  rintro ⟨F,hF,hg,hu⟩
  have hp := hF.comp (pair_analytic (B := B) h) (mapsTo_image _ _)
  refine ⟨hu.classical ho hi ((h.sufficient hg).classical ho hi
    (fun _ ht _ hx => (hp.joint _ ht _ hx).of_le (by simp))),?_⟩
  intro t ht x hx y hy hxy
  exact (hu t ht hx).trans ((congrArg (F t) (he.upper x hx y hy hxy)).trans (hu t ht hy).symm)

end Split
end Heat.Flows
