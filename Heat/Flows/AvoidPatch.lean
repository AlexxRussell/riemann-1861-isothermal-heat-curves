module

public import Heat.Flows.AvoidGood

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Avoid
open TopologicalSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} {k : ℕ}

variable {d : ℕ} {P : Signal V ι d} {b : Space d → ι → ℝ} {K : Set (Space d)}
    {a : Fin k → ι} {J : Space k →ₗ[ℝ] V} {x : Space d}

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- A full-rank test at a point remains a full-rank test throughout a
closed neighbourhood. The admissible perturbations are open and dense
on its intersection with the compact parameter set. -/
theorem around (hc : IsCompact K) (hj : ∀ x ∈ K, joint P x)
    (hp : ∀ x ∈ K, smooth P x) (hb : ∀ x ∈ K, offset b x) (hd : dimH K < k)
    (hx : x ∈ K) (hr : high (LinearMap.range (P x)) k) :
    ∃ C ∈ 𝓝 x, IsOpen (good P b (K ∩ C)) ∧ Dense (good P b (K ∩ C)) := by
  obtain ⟨a,J,hJ⟩ := rightInverse P hr
  obtain ⟨C,hu,hc',hi⟩ := exists_mem_nhds_isClosed_subset
    (invertible_near P a J (hp x hx) hJ)
  have hb' : ∀ z ∈ K ∩ C, offset b z := fun z hz => hb z hz.1
  exact ⟨C,hu,good_open (hc.inter_right hc') (fun z hz => hj z hz.1) hb',
    dense_one (a := a) (J := J) (fun _ hz => hi hz.2)
      (fun z hz => hp z hz.1) hb' ((dimH_mono inter_subset_left).trans_lt hd)⟩

variable [BaireSpace V]

theorem patch (hc : IsCompact K) (hj : ∀ x ∈ K, joint P x)
    (hp : ∀ x ∈ K, smooth P x) (hb : ∀ x ∈ K, offset b x) (hd : dimH K < k)
    (hr : ∀ x ∈ K, high (LinearMap.range (P x)) k) :
    IsOpen (good P b K) ∧ Dense (good P b K) := by
  refine ⟨good_open hc hj hb,?_⟩
  choose C hu ho hδ using fun x hx => around hc hj hp hb hd hx (hr x hx)
  obtain ⟨s,hs⟩ := hc.elim_nhds_subcover' C hu
  let D (j : ↥s) := good P b (K ∩ C j.val j.val.property)
  have ht : Dense (⋂ j, D j) :=
    dense_iInter_of_isOpen (fun j => ho _ j.val.property) (fun j => hδ _ j.val.property)
  refine ht.mono fun u h x hx => ?_
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iInter.mp h (⟨y,hy⟩ : ↥s) x ⟨hx,hy'⟩

end Avoid
end Heat.Flows
