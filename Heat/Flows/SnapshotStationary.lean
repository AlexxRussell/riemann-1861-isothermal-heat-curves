module

public import Heat.Flows.SnapshotVariation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}

variable {A H : Labels → Point} {W : Labels → Labels} {E : Point → Point → Prop}


lemma Pencil.stationary (h : Pencil B a b A H W) (hp : p ∈ B)
    (hn : first a b p ≠ 0) (hv : ∀ᶠ z in 𝓝 p, Fiber.variation a b z = 0)
    (hf : AnalyticAt ℝ f p) (hb : basicOnArcs a b B f)
    (hl : basicOnArcs a b B (laplacian f)) : laplacian f p = 0 := by
  have ha := h.chart.first p hp
  have hc := h.chart.second p hp
  have hh := (h.chart.dom.eventually_mem hp).mono fun _ hz => h.drift_z hz
  obtain ⟨hx,hy⟩ := Fiber.proportional_harmonic ha hc hn hv
    (hh.mono fun _ hz => hz.1) (hh.mono fun _ hz => hz.2)
  have hz : Heat.Flows.drift a b p = 0 := by
    simp [Heat.Flows.drift,pair,hx,hy]
  obtain ⟨k,hk⟩ := h.proportional hp hn hv.self_of_nhds
  obtain ⟨F,hF,he⟩ := analytic_factor h.chart.dom hp ha hc (h.chart.reg p hp) hf hb
  have ht := (h.chart.eliminate hp hF.contDiffAt he hl).1
  rw [LineChart.transverse,Pi.zero_apply,map_zero,add_zero] at ht
  rw [lap_congr he,lap_chain ha.contDiffAt hc.contDiffAt hF.contDiffAt,hz,map_zero,add_zero,
    hk,dotProduct_smul,ht,smul_zero]

lemma System.stationary_contradiction (h : System B I a b u) (hi : IsPreconnected I)
    (hp : p ∈ B) (hl : ∀ᶠ z in 𝓝 p, ∀ t ∈ I, laplacian (u t) z = 0) : False := by
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans _ hp)
  have he : u t =ᶠ[𝓝 p] u s := by
    filter_upwards [h.dom.eventually_mem hp,hl] with z hz hh
    have hd (r) (hr' : r ∈ I) : HasDerivAt (fun q => u q z) 0 r :=
      (h.heat.heat r hr' z hz).2.congr_deriv (hh _ hr')
    exact h.time.is_const_of_deriv_eq_zero hi
      (fun _ hy => (hd _ hy).differentiableAt.differentiableWithinAt)
      (fun _ hy => (hd _ hy).deriv) ht hs
  apply hr
  rw [grad_congr he,cross_self]

lemma Transfer.basic (h : Transfer B U a b f g)
    (hs : U ⊆ B) (hc : basicOnArcs a b B c) : basicOnArcs f g U c := by
  apply FiniteHeat.arcs_iff.mp
  intro y hy z hz e
  exact FiniteHeat.arcs_iff.mpr hc y (hs hy) z (hs hz)
    ((h U Subset.rfl _ Six.Pencil.Fits.arc).lower y hy z hz e)

end Snapshot
end Heat.Flows
