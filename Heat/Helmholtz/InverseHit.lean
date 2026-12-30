module

public import Heat.Helmholtz.InverseCount

@[expose] public section

/-! Tracking a finite family of additional polynomial conditions on simple roots. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (test liftRoot derivativeFamily)
variable {p : Point} {z : ℂ} {g : Point → ℂ}
  {F : Point → RingC} {A : Bin p} {ι : Type*} {H : ι → Point → RingC}


variable [Finite ι]

lemma stable_at (h : Tracked F p) (k : ∀ i, Tracked (H i) p)
    (hN : Nearby (hit F H) p)
    (hz : z ∈ simple F p) (hg : g p = z) (ha : AnalyticAt ℝ g p)
    (hu : ∀ᶠ t in 𝓝 (p,z), (F t.1).eval t.2 = 0 → t.2 = g t.1) :
    ∀ᶠ y in 𝓝 p, hit F H y (g y) ↔ hit F H p z := by
  obtain ⟨A,h⟩ := h
  choose D hd using k
  by_cases ht : hit F H p z
  · simp only [ht,iff_true]
    apply hN.follow ht (hu.mono (fun _ hy hh => hy hh.1))
    filter_upwards [h.avoids ha,eventually_all.mpr (fun i => (hd i).avoids ha)]
      with y hy hi hf
    by_cases hq : (F y).eval (g y) = 0
    · obtain ⟨i,hh⟩ := not_forall.mp (fun h' => hf ⟨hq,h'⟩)
      exact (hi i hh).mono fun _ hx he => hx (he.2 i)
    exact (hy hq).mono fun _ hx he => hx he.1
  obtain ⟨i,hi⟩ := not_forall.mp (fun hh => ht ⟨hz.1,hh⟩)
  rw [←hg] at hi
  filter_upwards [((hd i).follow ha).continuousAt.eventually_ne hi] with y hy
  exact iff_of_false (fun hf => hy (hf.2 i)) ht

def NearSimple (F : Point → RingC) (H : ι → Point → RingC) (p : Point) :=
  ∀ z, hit F H p z → (F p).derivative.eval z ≠ 0 →
    ∀ J ∈ 𝓝 z, closure (occurring (hit F H) J) ∈ 𝓝 p

theorem near_simple (F : Point → RingC) (H : ι → Point → RingC) :
    ∀ᶠ p in residual Point, (∀ᶠ y in 𝓝 p, Tracked F y) →
      (∀ i, Tracked (H i) p) → ∀ᶠ y in 𝓝 p, NearSimple F H y := by
  filter_upwards [ceiling F,nearby (hit F H)] with x hx hn ht hk
  obtain ⟨A,hA⟩ := ht.self_of_nhds
  choose! g he ha hs hu using (fun z (hz : z ∈ simple F x) => hA.simple_graph hz)
  have hf := finite_simple F x
  have hh : ∀ᶠ y in 𝓝 x, ∀ z ∈ simple F x,
      hit F H y (g z y) ↔ hit F H x z :=
    hf.eventually_all.mpr fun z hz =>
      stable_at ⟨A,hA⟩ hk hn hz (he z hz) (ha z hz) (hu z hz)
  have hg : ∀ᶠ y in 𝓝 x, ∀ z ∈ simple F x, AnalyticAt ℝ (g z) y :=
    hf.eventually_all.mpr fun z hz => (ha z hz).eventually_analyticAt
  filter_upwards [inject_candidates hf he ha,hf.eventually_all.mpr hs,
    hx ht,hg,eventually_eventually_nhds.mpr hh] with y hy hr hc hG hl
  intro w hw hd J hj
  have hI : (fun z => g z y) '' simple F x = simple F y :=
    eq_of_subset_of_ncard_le (image_subset_iff.mpr hr) (by rwa [hy.ncard_image])
      (finite_simple F y)
  have hw' : w ∈ simple F y := ⟨hw.1,hd⟩
  rw [←hI] at hw'
  obtain ⟨z,hz,rfl⟩ := hw'
  have hm := (hl.self_of_nhds z hz).mp hw
  filter_upwards [(hG z hz).continuousAt.preimage_mem_nhds hj,hl] with t hJ he
  exact subset_closure ⟨g z t,hJ,(he z hz).mpr hm⟩

end Heat.Helmholtz.Invertible
