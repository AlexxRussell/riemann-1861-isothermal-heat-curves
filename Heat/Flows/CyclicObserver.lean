module

public import Heat.Flows.CyclicCompanion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cyclic
open Snapshot FiniteHeat

variable {n d : ℕ} {G : Coeff n →ₗ[ℝ] Point} {A : Coeff n →L[ℝ] Coeff n}
    {v : Coeff n} {x : Point} {E : Point → Point → Prop} {B : Set Point}
    {ho : IsOpen B} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

variable {c : Coeff d}


def observe (A : Coeff n →L[ℝ] Coeff n) (L : Coeff n →ₗ[ℝ] ℝ) (d : ℕ) :
    Coeff n →L[ℝ] Coeff d :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun i : Fin d => L.comp (A^i.val).toLinearMap)

lemma observe_apply (L : Coeff n →ₗ[ℝ] ℝ) (w : Coeff n) (i : Fin d) :
    observe A L d w i = L ((A^i.val) w) := rfl

lemma Recurs.conjugate (h : Recurs A v c) (L : Coeff n →ₗ[ℝ] ℝ) :
    observe A L d (A v) = companion c (observe A L d v) := by
  funext i
  change L ((A^i.val) (A v)) = if he : i.val+1 < d then
    L ((A^(i.val+1)) v) else ∑ j, c j * L ((A^j.val) v)
  have hh : (A^i.val) (A v) = (A^(i.val+1)) v := by rw [pow_succ];rfl
  rw [hh]
  split
  · rfl
  next he =>
    have hd : i.val+1 = d := by omega
    unfold Recurs at h
    rw [hd,h,map_sum]
    simp only [map_smul,smul_eq_mul]

theorem Recurs.stretch (h : Recurs A v c) (L : Coeff n →ₗ[ℝ] ℝ) (t : ℝ) :
    observe A L d (evolve A v t) = evolve (companion c) (observe A L d v) t := by
  let w := fun s => observe A L d (evolve A v s)
  have hw (s : ℝ) (_ : s ∈ (Set.univ : Set ℝ)) : HasDerivAt w (companion c (w s)) s := by
    unfold w
    rw [← (h.evolution s).conjugate]
    exact (observe A L d).hasFDerivAt.comp_hasDerivAt _ (evolve_deriv _ _ _)
  obtain ⟨z,hz⟩ := evolve_unique _ isOpen_univ isPreconnected_univ (mem_univ 0) hw
  have he := hz 0 (mem_univ _)
  simp only [w,evolve_zero] at he
  rw [he]
  exact hz _ (mem_univ _)

end Cyclic
end Heat.Flows
