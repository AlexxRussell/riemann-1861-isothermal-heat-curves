module

public import Heat.Helmholtz.ConstantAtlas

@[expose] public section

/-! An exhaustive constant-mode classification at generic rank three. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Fiber.Envelope (shear)
open MixedWave (Stationary)
variable {B : Set Point} {a b c : Scalar} {μ ν σ d r s : ℝ}

variable {L : Atlas}

lemma Verified.oriented (h : Verified L) (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ ν σ) (hr : pairRank B a b = 3) (hz : ∀ x ∈ B, c x = d)
    (hs : Stationary B (shear a b r) b) : Oriented L B a b μ ν σ d r := by
  unfold Oriented
  split
  next ha => exact h.independent.cover ho hc ht hr hz hs ha
  next hn =>
    split
    next he =>
      subst r
      have he : shear a b 0 = a := by ext x; simp [shear]
      rw [he] at hn
      obtain ⟨x,hx,_⟩ := (Fiber.rank_three_data hr).2
      exact distance_pair ho hc ⟨x,hx⟩ ht ⟨d,hz⟩ hr hn
    next he => exact h.transnormal.cover ho hc ht hr hz he hn

theorem Verified.classify (h : Verified L) (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ ν σ) (hr : pairRank B a b = 3) (hz : ∀ x ∈ B, c x = d) :
    (∃! k, Case.Applies B a b k) ∧ ∀ k, Case.Applies B a b k → Generated L B a b μ ν σ d k := by
  refine ⟨unique_case ho (Reg.eigen_analytic ho ht.first) (Reg.eigen_analytic ho ht.second) hr,?_⟩
  intro k h'
  cases k with
  | general => exact h.general.cover ho hc ht hr hz h'
  | direct r => exact h.oriented ho hc ht hr hz h'
  | reverse => exact h.oriented ho hc (swapTriple ht) ((pair_swap ht ho hc).symm.trans hr) hz h'

end ConstantMode

end Heat.Helmholtz.Rational
