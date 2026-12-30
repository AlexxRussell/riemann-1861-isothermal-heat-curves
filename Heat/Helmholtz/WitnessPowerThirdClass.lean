module

public import Heat.Helmholtz.WitnessRanks

@[expose] public section

/-! The three possible cubic classes occur exactly on the listed coefficient strata. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Third

variable (a : Coeff)

open Classical in
def kind : Class := if flat a then .one else if reduced a then .two else .three

lemma marked_regular : ∃ p, regular A (second a) p := by
  by_cases hf : flat a
  · refine ⟨![-a.δ,0,0],fun hz => ?_⟩
    have hh := congrFun hz 2
    rw [second,Flows.Cubic.dA.grad,(profile a).gradient_B,cross_apply] at hh
    norm_num [F,P,Q,E,hf.1,hf.2.1,hf.2.2,Flows.Cubic.A,Real.exp_ne_zero] at hh
  by_cases hr : reduced a
  · obtain ⟨p,hp⟩ := marked a hr
    exact ⟨p,first_regular (variation a hr p hp)⟩
  obtain ⟨p,hp⟩ := (complete a ⟨hf,hr⟩).1.variation
  exact ⟨p,first_regular (wedge_first hp)⟩

lemma domain {U : Set Point} :
    Triple U A (second a) (C 2 (F a)) 1 4 9 ↔ ∀ p ∈ U, regular A (second a) p := by
  have h := (profile a).graph.triple_iff (U:=U)
  norm_num at h
  exact h

theorem classify {U : Set Point} (ho : IsOpen U) (hc : IsPreconnected U) (hu : U.Nonempty)
    (hr : ∀ p ∈ U, regular A (second a) p) :
    Belongs U A (second a) (C 2 (F a)) (kind a) := by
  have h := (profile a).classify ho hc hu hr
  change RankCase U A (second a) (C 2 (F a)) (pairRank U A (second a)) at h
  unfold kind
  split
  · rename_i hf
    rw [flat_rank a hf] at h
    exact h
  rename_i hf
  split
  · rename_i hs
    rw [reduced_rank a hs ho hu] at h
    exact h
  rename_i hs
  exact (((complete a ⟨hf,hs⟩).1.iff ho hc hu).mpr hr).2

theorem balls {U : Set Point} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ p R, 0 < R ∧ ball p R ⊆ U ∧ Triple (ball p R) A (second a) (C 2 (F a)) 1 4 9 ∧
      Belongs (ball p R) A (second a) (C 2 (F a)) (kind a) := by
  obtain ⟨p,R,hR,hs,hr⟩ := regular_ball anaA (anaB a) (marked_regular a) ho hu
  exact ⟨p,R,hR,hs,(domain a).mpr hr,
    classify a (open_ball p R) (preconnected_ball _ _) ⟨p,mem_ball hR⟩ hr⟩

end Third

end Power

end Heat.Helmholtz.Witness
