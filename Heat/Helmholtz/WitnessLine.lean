module

public import Heat.Helmholtz.WitnessPowerThirdCases

@[expose] public section

/-! Straight Gram variation. If one coefficient multiplies three invariant entries, the curvature vanishes. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

variable {s t r : Scalar} {i : Fin 3}

lemma straight_entry (h : Slice univ a b (tangent a b) (fun _ => 1))
    (hg : ∀ x, Flows.gram a b x i = f x)
    (hf : Along (tangent a b) f (fun y => s y * r y))
    (hr : Along (tangent a b) r (fun _ => 0))
    (hs : Along (tangent a b) s t) (p : Point) :
    first a b p i = s p * r p ∧ second a b p i = t p * r p := by
  have he (x) (_ : x ∈ (univ : Set Point)) := hg x
  constructor
  · simpa using h.first he hf p (mem_univ p)
  simpa [D_const] using h.second (mem_univ p) he hf (hs.mul hr)

lemma straight_wedge {v : Point}
    (h : ∀ i, first a b p i = s p * v i ∧ second a b p i = t p * v i) :
    wedge a b p = 0 := by
  have hf : first a b p = s p • v := funext fun i => (h i).1
  have hg : second a b p = t p • v := funext fun i => (h i).2
  rw [wedge,hf,hg,map_smul,map_smul,LinearMap.smul_apply,cross_self,smul_zero,smul_zero]

lemma rank_one (h : ∀ p, first a b p = 0) (U : Set Point) : pairRank U a b = 1 := by
  have hf : ¬ HasNonzero U (first a b) := fun ⟨p,_,hn⟩ => hn (h p)
  have hw : ¬ HasNonzero U (wedge a b) := fun ⟨p,_,hn⟩ => wedge_first hn (h p)
  have hv : ¬ HasNonzero U (volume a b) := fun ⟨p,_,hn⟩ => wedge_first (volume_wedge hn) (h p)
  simp [pairRank,hf,hw,hv]

lemma rank_two (h : ∀ p, wedge a b p = 0) (hf : HasNonzero U (first a b)) :
    pairRank U a b = 2 := by
  have hw : ¬ HasNonzero U (wedge a b) := fun ⟨p,_,hn⟩ => hn (h p)
  have hv : ¬ HasNonzero U (volume a b) := fun ⟨p,_,hn⟩ => volume_wedge hn (h p)
  simp [pairRank,hf,hw,hv]

end Heat.Helmholtz.Witness
