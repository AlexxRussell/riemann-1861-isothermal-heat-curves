module

public import Heat.Flows.TimeJet

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TimeSpace
open Snapshot Polynomial Thermal

variable {I : Set ℝ} {U V W : Submodule ℝ (I → ℝ)} {P : ℝ[X]} {t : ℝ}

theorem minimal_degree [FiniteDimensional ℝ V] (h : closed V)
    (hi : IsOpen I) (hc : IsPreconnected I) (ht : t ∈ I) :
    (minpoly ℝ h.D).natDegree = Module.finrank ℝ V := by
  refine le_antisymm ?_ (bound h hi hc ht (minpoly.monic (LinearMap.isIntegral h.D)) (minpoly.aeval ℝ h.D))
  exact (natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly h.D) h.D.charpoly_monic.ne_zero).trans_eq
    h.D.charpoly_natDegree

theorem same_polynomial [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (hi : IsOpen I) (hc : IsPreconnected I) (ht : t ∈ I) (hu : closed U) (hv : closed V)
    (he : minpoly ℝ hu.D = minpoly ℝ hv.D) : U ⊔ V = U := by
  have hm : aeval hv.D (minpoly ℝ hu.D) = 0 := by rw [he]; exact minpoly.aeval ℝ hv.D
  have hd := bound (hu.sup hv) hi hc ht (minpoly.monic (LinearMap.isIntegral hu.D))
    (kills_sup hu hv (minpoly.aeval ℝ hu.D) hm)
  rw [minimal_degree hu hi hc ht] at hd
  exact (Submodule.eq_of_le_of_finrank_le le_sup_left hd).symm

/-- Given derivative-invariant spaces, if any two distinct members sum
to W then all but finitely many members equal W. No eigenvalue splitting
is required over the real numbers. -/
theorem exceptional {α : Type*} [FiniteDimensional ℝ W]
    (hi : IsOpen I) (hc : IsPreconnected I) (ht : t ∈ I) (hw : closed W)
    (S : α → Submodule ℝ (I → ℝ)) (hs : ∀ x, S x ≤ W) (hd : ∀ x, closed (S x))
    (hp : ∀ x y, x ≠ y → S x ⊔ S y = W) :
    {x | S x ≠ W}.Finite := by
  let := fintypeSubtypeMonicDvd hw.D.charpoly hw.D.charpoly_monic.ne_zero
  have hf (x) : FiniteDimensional ℝ (S x) :=
    FiniteDimensional.of_injective _ (Submodule.inclusion_injective (hs x))
  let key : {x // S x ≠ W} → {P : ℝ[X] // P.Monic ∧ P ∣ hw.D.charpoly} :=
    fun x => ⟨minpoly ℝ (hd x.val).D,minpoly.monic (LinearMap.isIntegral (hd x.val).D),
      divides (hd x.val) hw (hs x.val) hw.D.aeval_self_charpoly⟩
  have hk : Function.Injective key := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    have hh := same_polynomial hi hc ht (hd x.val) (hd y.val) (congrArg Subtype.val he)
    exact x.property (hh.symm.trans (hp _ _ hn))
  exact Finite.of_injective key hk

end TimeSpace
end Heat.Flows
