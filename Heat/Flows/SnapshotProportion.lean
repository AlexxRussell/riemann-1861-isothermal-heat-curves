module

public import Heat.Flows.SnapshotGeneric

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}


lemma proportional_iff (hr : regular a b p) :
    Fiber.variation a b p = 0 ↔ ∃ k : ℝ, first a b p = k • gram a b p := by
  have hn : gram a b p ≠ 0 := fun he => (Fiber.gram_pos hr).ne' (congrFun he 0)
  refine ⟨fun hv => parallel hv hn,?_⟩
  rintro ⟨k,hk⟩
  rw [Fiber.variation,hk,map_smul,cross_self,smul_zero]

theorem Chart.variation_change (h : Chart B a b)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ B, ContDiffAt ℝ 2 g y)
    (hF : basicOnArcs a b B f) (hG : basicOnArcs a b B g)
    (hp : p ∈ B) (hr : regular f g p) :
    Fiber.variation a b p = 0 ↔ Fiber.variation f g p = 0 := by
  obtain ⟨r,s,t,v,hn,hl,hm,he,_⟩ := h.disc_change hf hg hF hG hp hr
  rw [proportional_iff (h.reg _ hp),proportional_iff hr,he,gram_transform hl hm]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(r*v-s*t)*k,by rw [hk,map_smul,mul_smul]⟩
  rintro ⟨k,hk⟩
  refine ⟨(r*v-s*t)⁻¹*k,gramAction_inj hn ?_⟩
  rw [map_smul,mul_smul,← hk,inv_smul_smul₀ hn]

theorem System.variation_change (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hr : regular (u t) (u s) p) :
    Fiber.variation a b p ≠ 0 ↔ Fiber.variation (u t) (u s) p ≠ 0 :=
  not_congr (h.toChart.variation_change (h.smooth ht) (h.smooth hs)
    (h.basic _ ht) (h.basic _ hs) hp hr)

/-- The open dense nonproportional locus can be read directly from
the original labels, even though only the snapshots are analytic. -/
theorem System.generic_variation (h : System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ z ∈ B, arcRank a b B z = 2) (hn : B.Nonempty) :
    Generic B (fun z => Fiber.variation a b z ≠ 0) := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans p hp)
  apply (h.nonproportional hi hm ht hs hp hr).imp
  intro z hz he
  exact (h.variation_change ht hs hz (first_regular (Fiber.variation_regular he))).mpr he

theorem System.open_variation (h : System B I a b u) :
    IsOpen {x | x ∈ B ∧ Fiber.variation a b x ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,hv⟩
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans _ hp)
  have hn := (h.variation_change ht hs hp hr).mp hv
  have ha := h.analytic _ ht p hp
  have hb := h.analytic _ hs p hp
  have hc : AnalyticAt ℝ (Fiber.variation (u t) (u s)) p :=
    anaCross (anaGram ha hb) (anaFirst ha hb)
  filter_upwards [h.dom.eventually_mem hp,hc.continuousAt.eventually_ne hn] with z hz he
  exact ⟨hz,(h.variation_change ht hs hz (first_regular (Fiber.variation_regular he))).mpr he⟩

end Snapshot
end Heat.Flows
