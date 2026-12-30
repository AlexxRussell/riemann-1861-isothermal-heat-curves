module

public import Heat.Flows.SnapshotSecant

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


structure Pencil (B : Set Point) (a b : Scalar) (A H : Labels → Point) (W : Labels → Labels)
    : Prop where
  chart : LineChart B a b A H W 0
  base : AnalyticOnNhd ℝ A (pair a b '' B)
  line : AnalyticOnNhd ℝ H (pair a b '' B)
  drift : AnalyticOnNhd ℝ W (pair a b '' B)
  ne : ∀ z ∈ B, H (pair a b z) ≠ 0

/-- Pick two sections through prescribed points of the same plaque.
The difference fixes a real analytic line direction, including at
a critical point of the parametrization along the plaque. -/
theorem Chart.pencil (h : Chart B a b) (ha : AnalyticOnNhd ℝ a B)
    (hb : AnalyticOnNhd ℝ b B) (hm : ∀ z ∈ B, arcRank a b B z = 2)
    (hd : basicOnArcs a b B (drift a b)) (hp : p ∈ B)
    (hy : y ∈ arc a b B p) (hn : gram a b y ≠ gram a b p) :
    ∃ U ⊆ B, p ∈ U ∧ IsPreconnected U ∧ ∃ A H W, Pencil U a b A H W ∧
      A (pair a b p) = gram a b p ∧ H (pair a b p) = gram a b y - gram a b p := by
  obtain ⟨σ,hσ,h₁,h₂⟩ := h.slice ha hb hp (mem_arc _ _ hp)
  obtain ⟨τ,hτ,h₃,h₄⟩ := h.slice ha hb hp hy
  let A := gram a b ∘ σ
  let H := (gram a b ∘ τ) - A
  let W := drift a b ∘ σ
  have hA : A (pair a b p) = gram a b p := congrArg (gram a b) hσ
  have hH : H (pair a b p) = gram a b y - gram a b p := by simp [H,hτ,hA]
  have hs : σ (pair a b p) ∈ B := hσ.symm ▸ hp
  have ht : τ (pair a b p) ∈ B := hτ.symm ▸ (on_arc hy).1
  have hA' : AnalyticAt ℝ A (pair a b p) := (anaGram (ha _ hs) (hb _ hs)).comp h₁
  have hH' : AnalyticAt ℝ H (pair a b p) := ((anaGram (ha _ ht) (hb _ ht)).comp h₃).sub hA'
  have hW : AnalyticAt ℝ W (pair a b p) := (drift_analytic (ha _ hs) (hb _ hs)).comp h₁
  have hne : H (pair a b p) ≠ 0 := by rw [hH]; exact sub_ne_zero.mpr hn
  have hc := pair_continuous (ha _ hp).continuousAt (hb _ hp).continuousAt
  have hq := hc.eventually (hA'.eventually_analyticAt.and (hH'.eventually_analyticAt.and
    (hW.eventually_analyticAt.and (hH'.continuousAt.eventually_ne hne))))
  obtain ⟨U,ho,hu,hx,hsub⟩ := neighborhood_ball
    ((h.dom.eventually_mem hp).and (h₂.and (h₄.and hq)))
  have sub : U ⊆ B := fun _ hz => (hsub _ hz).1
  have hh (z) (hz : z ∈ U) := (hsub z hz).2.2.2
  refine ⟨U,sub,hx,hu,A,H,W,⟨?_,?_,?_,?_,fun z hz => (hh z hz).2.2.2⟩,hA,hH⟩
  · refine ⟨ho,fun _ hz => ha _ (sub hz),fun _ hz => hb _ (sub hz),
      fun _ hz => h.reg _ (sub hz),?_,?_⟩
    · intro z hz
      obtain ⟨hz',hσ',hτ',_⟩ := hsub z hz
      obtain ⟨r,hr⟩ := gram_line hz' (hm z hz') hσ' hτ' (sub_ne_zero.mp (hh z hz).2.2.2)
      refine ⟨r,hr,?_⟩
      rw [Pi.zero_apply,smul_zero,add_zero]
      exact hd z hz' z (mem_arc a b hz') _ hσ'
    intro T hT ht z hz
    have hzb := sub (hT hz)
    have hr : RegularArc a b B z := ⟨h.dom,hzb,ha,hb,fun _ hw => h.reg _ (on_arc hw).1⟩
    exact rank_two_sub hr (hm _ hzb) ht (hT.trans sub) hz
  · rintro _ ⟨z,hz,rfl⟩
    exact (hh z hz).1
  · rintro _ ⟨z,hz,rfl⟩
    exact (hh z hz).2.1
  rintro _ ⟨z,hz,rfl⟩
  exact (hh z hz).2.2.1

end Snapshot
end Heat.Flows
