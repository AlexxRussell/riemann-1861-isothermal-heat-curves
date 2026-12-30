module

public import Heat.Flows.SnapshotShrink
public import Heat.Helmholtz.Proportional

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}


lemma Chart.slice (h : Chart B a b) (ha : AnalyticOnNhd ℝ a B)
    (hb : AnalyticOnNhd ℝ b B) (hp : p ∈ B) (hy : y ∈ arc a b B p) :
    ∃ σ : Labels → Point, σ (pair a b p) = y ∧ AnalyticAt ℝ σ (pair a b p) ∧
      ∀ᶠ z in 𝓝 p, σ (pair a b z) ∈ arc a b B z := by
  obtain ⟨U,hu,V,hv,he⟩ := h.link hp hy
  have hy' := (on_arc hy).1
  obtain ⟨σ,hσ,hc,hq⟩ := analytic_section (ha _ hy') (hb _ hy') (h.reg _ hy')
  have hm := pair_eq_iff.mpr (on_arc hy).2
  rw [hm] at hσ hc hq
  have ht := pair_continuous (ha _ hp).continuousAt (hb _ hp).continuousAt
  refine ⟨σ,hσ,hc,?_⟩
  filter_upwards [hu,ht.eventually hq,
    ht.eventually (hc.continuousAt.eventually (show V ∈ 𝓝 (σ (pair a b p)) by rwa [hσ]))]
    with z hz hze hz'
  exact he _ hz _ hz' hze.symm

lemma gram_line (hp : p ∈ B) (hr : arcRank a b B p = 2)
    (hx : x ∈ arc a b B p) (hy : y ∈ arc a b B p) (hn : gram a b y ≠ gram a b x) :
    ∃ r : ℝ, gram a b p = gram a b x + r • (gram a b y - gram a b x) := by
  obtain ⟨_,he⟩ := (rank_two_test hx).mp hr
  obtain ⟨r,hr⟩ := parallel (he y hy _ (mem_arc a b hp)) (sub_ne_zero.mpr hn)
  exact ⟨r,by rw [← hr];abel⟩

lemma drift_analytic (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (drift a b) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact Fiber.anaLap ha
  · exact Fiber.anaLap hb

end Snapshot
end Heat.Flows
