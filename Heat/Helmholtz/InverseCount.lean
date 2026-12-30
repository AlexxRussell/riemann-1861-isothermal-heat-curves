module

public import Heat.Helmholtz.InverseSimple

@[expose] public section

/-! The number of simple roots is lower semicontinuous and therefore locally constant on a dense open set. -/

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


lemma inject_candidates {S : Set ℂ} (hs : S.Finite) {g : ℂ → Point → ℂ}
    (he : ∀ z ∈ S, g z p = z) (ha : ∀ z ∈ S, AnalyticAt ℝ (g z) p) :
    ∀ᶠ y in 𝓝 p, InjOn (fun z => g z y) S := by
  suffices ∀ᶠ y in 𝓝 p, ∀ z ∈ S, ∀ w ∈ S, g z y = g w y → z = w from
    this.mono fun _ hy _ hz _ hw => hy _ hz _ hw
  apply hs.eventually_all.mpr
  intro z hz
  apply hs.eventually_all.mpr
  intro w hw
  by_cases heq : z = w
  · exact Eventually.of_forall (fun _ _ => heq)
  have hn : g z p - g w p ≠ 0 := by rw [he _ hz,he _ hw]; exact sub_ne_zero.mpr heq
  filter_upwards [((ha z hz).sub (ha w hw)).continuousAt.eventually_ne hn] with y hy h
  exact (hy (sub_eq_zero.mpr h)).elim

lemma Tracks.lower (h : Tracks p F A) :
    ∀ᶠ y in 𝓝 p, (simple F p).ncard ≤ (simple F y).ncard := by
  choose! g he ha hs _ using (fun z (hz : z ∈ simple F p) => h.simple_graph hz)
  have hf := finite_simple F p
  filter_upwards [inject_candidates hf he ha,hf.eventually_all.mpr hs] with y hy hr
  exact ncard_le_ncard_of_injOn _ hr hy (finite_simple _ _)

def Tracked (F : Point → RingC) (p : Point) := ∃ A : Bin p, Tracks p F A

lemma Tracked.lower (h : Tracked F p) :
    ∀ᶠ y in 𝓝 p, (simple F p).ncard ≤ (simple F y).ncard := by
  obtain ⟨_,h⟩ := h
  exact h.lower

lemma ceiling (F : Point → RingC) :
    ∀ᶠ p in residual Point, (∀ᶠ y in 𝓝 p, Tracked F y) →
      ∀ᶠ y in 𝓝 p, (simple F y).ncard ≤ (simple F p).ncard := by
  have hh : ∀ᶠ p in residual Point, ∀ n : ℕ, (simple F p).ncard ≤ n →
      closure {y | (simple F y).ncard ≤ n} ∈ 𝓝 p :=
    eventually_countable_forall.mpr fun n => inside {y | (simple F y).ncard ≤ n}
  filter_upwards [hh] with x hx ht
  filter_upwards [ht,hx _ le_rfl] with y hy hc
  obtain ⟨_,hz,hw⟩ := mem_closure_iff_nhds.mp hc _ hy.lower
  exact le_trans hz hw

end Heat.Helmholtz.Invertible
