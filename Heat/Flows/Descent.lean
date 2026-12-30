module

public import Heat.Flows.Quadratic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Automatic global descent on a convex set. A segment between points of
one quadratic fibre traces its image twice. The local identity at the
midpoint propagates by real analyticity. -/

namespace Quadratic

def chord (p q : Point) (t : ℝ) := (1-t) • p + t • q

lemma chord_analytic (p q : Point) (t : ℝ) : AnalyticAt ℝ (chord p q) t := by
  have h : AnalyticAt ℝ (fun t : ℝ => 1-t) t := analyticAt_const.sub analyticAt_id
  exact (h.smul analyticAt_const).add (analyticAt_id.smul analyticAt_const)

lemma chord_swap (p q : Point) (t : ℝ) : chord p q t = chord q p (1-t) := by
  unfold chord
  rw [sub_sub_cancel,add_comm]

lemma chord_mid (p q : Point) : chord p q (1/2) = chord q p (1/2) := by
  rw [chord_swap,show (1:ℝ)-1/2=1/2 by norm_num]

variable {a b u : Scalar} {r s : ℝ} {p q : Point} {B : Set Point}

lemma in_chord (hc : Convex ℝ B) (hp : p ∈ B) (hq : q ∈ B) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : chord p q t ∈ B :=
  hc hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem chord_same (ha : OfDegreeTwo a r) (he : a p = a q) (t : ℝ) :
    a (chord p q t) = a (chord q p t) := by
  obtain ⟨c,hc⟩ := ha.segment p q
  rw [chord_swap q p]
  unfold chord
  rw [hc,hc,he]
  ring

theorem descent (ho : IsOpen B) (hc : Convex ℝ B)
    (ha : OfDegreeTwo a r) (hb : OfDegreeTwo b s) (hr : ∀ x ∈ B, regular a b x)
    (hu : AnalyticOnNhd ℝ u B) (h : basicOnArcs a b B u)
    (hp : p ∈ B) (hq : q ∈ B) (he : pair a b p = pair a b q) : u p = u q := by
  let m := chord p q (1/2)
  have hmid : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hm : m ∈ B := in_chord hc hp hq hmid
  obtain ⟨F,_,hF⟩ := local_profile ho hm ha.smooth.contDiffAt hb.smooth.contDiffAt
    (hr m hm) (hu m hm).contDiffAt h
  have hpq : Tendsto (chord p q) (𝓝 (1/2)) (𝓝 m) := (chord_analytic p q _).continuousAt
  have hqp : Tendsto (chord q p) (𝓝 (1/2)) (𝓝 m) := by
    unfold m
    rw [chord_mid p q]
    exact (chord_analytic q p _).continuousAt
  have hh : u ∘ chord p q =ᶠ[𝓝 (1/2)] u ∘ chord q p := by
    filter_upwards [hpq.eventually hF,hqp.eventually hF] with t h₁ h₂
    have hx : pair a b (chord p q t) = pair a b (chord q p t) :=
      pair_eq_iff.mpr ⟨chord_same ha (pair_eq_iff.mp he).1 t,chord_same hb (pair_eq_iff.mp he).2 t⟩
    simp only [Function.comp_apply,h₁,h₂,hx]
  have hm₁ : AnalyticOnNhd ℝ (u ∘ chord p q) (Icc 0 1) :=
    fun t ht => (hu _ (in_chord hc hp hq ht)).comp (chord_analytic p q t)
  have hm₂ : AnalyticOnNhd ℝ (u ∘ chord q p) (Icc 0 1) :=
    fun t ht => (hu _ (in_chord hc hq hp ht)).comp (chord_analytic q p t)
  simpa [chord] using (hm₁.eqOn_of_preconnected_of_eventuallyEq hm₂ isPreconnected_Icc
    hmid hh (show (0:ℝ) ∈ Icc (0:ℝ) 1 from left_mem_Icc.mpr zero_le_one))

end Quadratic

variable {a b u : Scalar} {B : Set Point}

theorem labels_open (ho : IsOpen B) (ha : ∀ p ∈ B, ContDiffAt ℝ 2 a p)
    (hb : ∀ p ∈ B, ContDiffAt ℝ 2 b p) (hr : ∀ x ∈ B, regular a b x) :
    IsOpen (pair a b '' B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨σ,hσ,hc,hq,_⟩ := arc_section ho hp (ha _ hp) (hb _ hp) (hr p hp)
  have hm : ∀ᶠ q in 𝓝 (pair a b p), σ q ∈ B := hc.continuousAt (ho.mem_nhds (by rwa [hσ]))
  filter_upwards [hm,hq] with q hq he
  exact ⟨σ q,hq,he⟩

theorem global_profile (ho : IsOpen B) (ha : ∀ p ∈ B, ContDiffAt ℝ 2 a p)
    (hb : ∀ p ∈ B, ContDiffAt ℝ 2 b p) (hr : ∀ x ∈ B, regular a b x)
    (hu : ∀ p ∈ B, ContDiffAt ℝ 2 u p)
    (he : ∀ p ∈ B, ∀ q ∈ B, pair a b p = pair a b q → u p = u q) :
    ∃ F : Labels → ℝ, (∀ q ∈ pair a b '' B, ContDiffAt ℝ 2 F q) ∧
      ∀ p ∈ B, u p = F (pair a b p) := by
  classical
  have h (q : Labels) (hq : q ∈ pair a b '' B) : ∃ x ∈ B, pair a b x = q := hq
  choose! g hg hg' using h
  let F := u ∘ g
  have hf (p) (hp : p ∈ B) : u p = F (pair a b p) := by
    have hm := mem_image_of_mem (pair a b) hp
    exact he p hp _ (hg _ hm) (hg' _ hm).symm
  refine ⟨F,?_,hf⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨σ,hσ,hc,hq,_⟩ := arc_section ho hp (ha _ hp) (hb _ hp) (hr p hp)
  have hm : ∀ᶠ q in 𝓝 (pair a b p), σ q ∈ B := hc.continuousAt (ho.mem_nhds (by rwa [hσ]))
  have h' : ContDiffAt ℝ 2 u (σ (pair a b p)) := by rw [hσ]; exact hu _ hp
  apply (h'.comp _ hc).congr_of_eventuallyEq
  filter_upwards [hm,hq] with q hq he'
  simpa only [Function.comp_apply,he'] using (hf _ hq).symm


end Heat.Flows
