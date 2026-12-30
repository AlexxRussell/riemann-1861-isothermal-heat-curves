module

public import Heat.Flows.FieldClassification

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Polynomial

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {A : Module.End ℝ V} {C : Module.End ℝ W} {P : ℝ[X]} {k : ℕ}

/-- A linear observation determines a state whenever it vanishes on
the whole cyclic subspace only at the zero state. -/
structure Observation (A : Module.End ℝ V) (k : ℕ) where
  read : V →ₗ[ℝ] (Fin k → ℝ)
  detects : ∀ S : Submodule ℝ V, (∀ y ∈ S, A y ∈ S) →
    (∀ y ∈ S, read y = 0) → ∀ y ∈ S, y = 0

namespace Observation

def pull (o : Observation C k) (L : V →ₗ[ℝ] W) (hi : Function.Injective L)
    (h : ∀ y, L (A y) = C (L y)) : Observation A k where
  read := o.read.comp L
  detects := by
    intro S hs h₀ y hy
    apply hi
    rw [map_zero]
    apply o.detects (S.map L) _ _ _ ⟨y,hy,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨A z,hs z hz,h z⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h₀ z hz

def record (o : Observation A k) (d : ℕ) :
    V →ₗ[ℝ] (Fin d → Fin k → ℝ) :=
  LinearMap.pi fun i => o.read.comp (A ^ i.val)

lemma determines (o : Observation A k) (hm : P.Monic) {v : V} (hv : aeval A P v = 0)
    (hz : o.record P.natDegree v = 0) : v = 0 := by
  obtain ⟨h,hs⟩ := cycle hm hv
  apply o.detects _ hs _ _ h
  suffices cycleSpan A v P.natDegree ≤ LinearMap.ker o.read from fun _ hy => this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact congrFun hz i

theorem bound (o : Observation A k) (hm : P.Monic)
    (hf : FiniteDimensional ℝ (V ⧸ LinearMap.ker (aeval A P)))
    (hd : Module.finrank ℝ (V ⧸ LinearMap.ker (aeval A P)) ≤ 1) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ 1 + P.natDegree*k := by
  let K := LinearMap.ker (aeval A P)
  let L := K.mkQ.prod (o.record P.natDegree)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have hh : K.mkQ v = 0 := congrArg Prod.fst hv
    have hk : v ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hh
    exact o.determines hm hk (congrArg Prod.snd hv)
  refine ⟨FiniteDimensional.of_injective L hi,?_⟩
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  refine hh.trans ?_
  rw [Module.finrank_prod]
  exact Nat.add_le_add hd (by simp [Module.finrank_pi_fintype])

end Observation

end Fields
end Heat.Flows
