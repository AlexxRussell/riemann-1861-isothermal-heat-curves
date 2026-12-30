module

public import Heat.Flows.EnergyCoisometry

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Energy
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (L : ℕ → H →L[ℝ] ℝ) {m n : ℕ} {x y : H}

open scoped lp
open TopologicalSpace
open ContinuousLinearMap

/-- The map from a fixed sequence space has precisely the prescribed
energy balls as its images, also for finite-dimensional targets. -/
theorem synthesis [SecondCountableTopology H] :
    ∃ (A : ℓ²(ℕ,ℝ) →L[ℝ] H) (T U : H →L[ℝ] H),
      A ∘L A.adjoint = 1 ∧ Function.Surjective A ∧
      T.IsPositive ∧ ‖T‖ ≤ 1 ∧ U.IsPositive ∧ ‖U‖ ≤ 1 ∧ U*U = T ∧
      (∀ x, Tendsto (fun n => resolvent L n x) atTop (𝓝 (T x))) ∧
      (∀ x, x ∈ Set.range (U ∘L A) ↔ Summable (fun i => (L i x)^2)) ∧
      ∀ x b, 0 ≤ b → ((∀ n, cost L n x ≤ b^2) ↔ ∃ z, ‖z‖ ≤ b ∧ U (A z) = x) := by
  obtain ⟨A,hA,ha⟩ := coisometry (H := H)
  obtain ⟨T,U,hT,h₁,hU,h₂,he,hs,hr,hb⟩ := representation L
  refine ⟨A,T,U,hA,ha,hT,h₁,hU,h₂,he,hs,?_,?_⟩
  · intro x
    rw [←hr]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨A z,rfl⟩
    rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := ha y
    exact ⟨z,rfl⟩
  intro x b hp
  rw [hb _ _ hp]
  have hj : Isometry A.adjoint := A.adjoint.isometry_iff_adjoint_comp_self.mpr (by simpa using hA)
  have hn (y : H) : ‖A.adjoint y‖ = ‖y‖ := hj.norm_map_of_map_zero (map_zero _) _
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨A.adjoint y,(hn y).trans_le hy,?_⟩
    have h : A (A.adjoint y) = y := congrArg (fun T : H →L[ℝ] H => T y) hA
    rw [h]
  rintro ⟨z,hz,rfl⟩
  refine ⟨A z,?_ ,rfl⟩
  have hh : ‖A.adjoint‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun y => by rw [hn,one_mul]
  rw [adjoint.norm_map] at hh
  exact (A.le_of_opNorm_le hh z).trans (by rwa [one_mul])

end Energy
end Heat.Flows
