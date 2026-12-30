module

public import Heat.Flows.AnalyticDependence
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace SpatialField
open Thermal FiniteHeat Polynomial
open scoped Topology

open Shift
variable {U : Region} {J : Type*}

/-- Spatially analytic heat jets with a discrete shift replacing the
time derivative. Their entries are the values of actual analytic functions. -/
def caloricRows (U : Region) (F : ℕ → RingOf U) : Prop :=
  ∀ n, partialD U 0 (partialD U 0 (F n)) + partialD U 1 (partialD U 1 (F n)) +
    partialD U 2 (partialD U 2 (F n)) = F (n+1)

variable (K : Type) [Field K] [Algebra (RingOf U) K] [IsFractionRing (RingOf U) K]

lemma caloric_lift (F : ℕ → RingOf U) (hh : caloricRows U F) :
    caloric (D U K) (fun n => embed U K (F n)) := by
  unfold caloric
  funext n
  simp only [Pi.add_apply,diff,Function.comp_apply,D_embed,←map_add,hh n]
  rfl

include K in
theorem real_recurrence (F : J → ℕ → RingOf U)
    (h : ∀ a, caloricRows U (F a)) (hg : ∀ a i, caloricRows U (partialD U i ∘ F a))
    (c : U.space → Fin 4 → ℝ) (hc : ∀ x, c x ≠ 0) (hs : rows F ⊆ kernelRows U c) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree ≤ 3 ∧
      ∀ a i n, ∑ j : Fin 4, algebraMap ℝ (RingOf U) (P.coeff j.val) *
        partialD U i (F a (n+j.val)) = 0 := by
  have hf (a) : caloric (D U K) (sequences K F a) := caloric_lift K _ (h a)
  have hd (a) (i) : caloric (D U K) (diff (D U K i) (sequences K F a)) := by
    have he : diff (D U K i) (sequences K F a) =
        fun n => embed U K (partialD U i (F a n)) := by
      funext n
      exact D_embed U K i _
    rw [he]
    exact caloric_lift K _ (hg a i)
  obtain ⟨R,hr,h₃,hi⟩ := dependence K F c hc hs
  have := charZero_of_injective_ringHom (realMap U K).injective
  obtain ⟨Q,hQ,hl,hstat,he⟩ := rigidity (positive U K) hf hd hi hr h₃
  obtain ⟨P,hP,hp,hpq⟩ := real_polynomial U K hQ hstat
  refine ⟨P,hP,hp.trans_le (hl.trans h₃),fun a i n => ?_⟩
  have hq : act Q (diff (D U K i) (sequences K F a)) = 0 := (he Q).mpr dvd_rfl a i
  have hh := congrFun hq n
  rw [expand _ _ _ (hl.trans h₃),←hpq] at hh
  apply injective U K
  rw [map_sum,map_zero]
  simpa only [coeff_map,realMap,RingHom.comp_apply,map_mul,diff,Function.comp_apply,
    sequences,D_embed,Pi.zero_apply] using hh

end SpatialField
end Heat.Flows
