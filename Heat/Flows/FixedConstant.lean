module

public import Heat.Flows.AnalyticData

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace SpatialField
open Thermal FiniteHeat Polynomial
open scoped Topology

variable {U : Region} {I : Set ℝ} {E : Point → Point → Prop}

def evaluate (U : Region) (x : U.space) : RingOf U →+* ℝ where
  toFun v := v.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- A pointwise order bound of three forces a common constant-coefficient
equation. There is no regularity assumption on the original choice of
annihilators or their roots. -/
theorem global_equation (hi : IsOpen I)
    (h : ∀ x ∈ U.space, ∃ P : ℝ[X], P.Monic ∧ P.natDegree ≤ 3 ∧
      Fixed.annihilates U.space E I x P) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree ≤ 3 ∧
      ∀ x ∈ U.space, Fixed.annihilates U.space E I x P := by
  choose P hm hl he using fun x : U.space => h x x.property
  let c : U.space → Fin 4 → ℝ := fun x i => (P x).coeff i.val
  have hn (x : U.space) : c x ≠ 0 := by
    intro hz
    have h₀ : (P x).coeff (P x).natDegree = 0 := congrFun hz
      ⟨(P x).natDegree,Nat.lt_succ_of_le (hl x)⟩
    exact one_ne_zero ((hm x).coeff_natDegree.symm.trans h₀)
  let F := data (U := U) (E := E) hi
  have hF (a) : caloricRows U (F a) :=
    lift_rows (entry_analytic hi a) (entry_heat hi a)
  have hg (a) (i) : caloricRows U (partialD U i ∘ F a) :=
    lift_gradient (entry_analytic hi a) (entry_heat hi a) i
  obtain ⟨Q,hQ,h₃,hq⟩ := real_recurrence (FractionRing (RingOf U)) F hF hg c hn
    (kernel_data hi P hl he)
  refine ⟨Q,hQ,h₃,fun x hx u hu t ht => ?_⟩
  funext i
  let a : sample U E I := (⟨u,hu⟩,⟨t,ht⟩)
  have hw := congrArg (evaluate U ⟨x,hx⟩) (hq a i 0)
  rw [map_sum,map_zero] at hw
  rw [applied_formula h₃]
  refine Eq.trans ?_ hw
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,zero_add]
  have hd := data_apply hi a j.val i ⟨x,hx⟩
  exact congrArg (Q.coeff j.val * ·) hd.symm

end SpatialField
namespace Fixed
open FiniteHeat Snapshot Polynomial

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {t : ℝ}

theorem constant_polynomial (h : Chart B a b) (hc : IsPreconnected B)
    (hn : B.Nonempty) (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I)
    (hr : ∀ p ∈ B, ∀ v, direction a b p v → small B (fibres a b) I p v 3) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree ≤ 3 ∧
      ∀ p ∈ B, annihilates B (fibres a b) I p P := by
  apply SpatialField.global_equation (U := ⟨B,h.dom,hc,hn⟩) hi
  intro p hp
  obtain ⟨P,hm,hl,he,_⟩ := optimal h hp hi hj ht (hr _ hp)
  exact ⟨P,hm,hl,(he _).mpr dvd_rfl⟩

end Fixed
end Heat.Flows
