module

public import Heat.Flows.SeriesWeight

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Series
open scoped RealInnerProductSpace lp
open InnerProductSpace TopologicalSpace


open ContinuousLinearMap

/-- Resolvent data for a prescribed system of linear equations.
The even rows enforce that system and the odd rows control the
within-block coefficients with exponentially increasing weights. -/
structure Resolution (K : Submodule ℝ Domain) where
  equations : ℕ → Domain →L[ℝ] ℝ
  describes : ∀ x, (∀ i, equations i x = 0) ↔ x ∈ K
  A : Domain →L[ℝ] Domain
  coisometry : A ∘L A.adjoint = 1
  onto : Function.Surjective A
  T : Domain →L[ℝ] Domain
  positive : T.IsPositive
  contract : ‖T‖ ≤ 1
  strong : ∀ x, Tendsto (fun n => Energy.resolvent (combine equations) n x) atTop (𝓝 (T x))
  U : Domain →L[ℝ] Domain
  positive_root : U.IsPositive
  root_norm : ‖U‖ ≤ 1
  square : U*U = T
  image : ∀ x, x ∈ Set.range (U ∘L A) ↔ x ∈ K ∧ finite x
  ball : ∀ x b, 0 ≤ b → ((∀ n, Energy.cost (combine equations) n x ≤ b^2) ↔
    ∃ z, ‖z‖ ≤ b ∧ U (A z) = x)

theorem resolve (K : Submodule ℝ Domain) (hk : IsClosed (K : Set Domain)) :
    Nonempty (Resolution K) := by
  let := countable
  obtain ⟨L,hL⟩ := constraints K hk
  obtain ⟨A,T,U,ha,ho,hp,hc,hu,hn,hs,ht,hi,hb⟩ := Energy.synthesis (combine L)
  exact ⟨⟨L,hL,A,ha,ho,T,hp,hc,ht,U,hu,hn,hs,
    fun x => by rw [hi,finite_iff,hL],hb⟩⟩

variable {V : Type} [AddCommGroup V] [Module ℝ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℝ V] [CompleteSpace V] [T2Space V]


variable (S : Scale V) (d : ℕ → V)

abbrev Index := {w : ℕ → ℕ → ℕ // S.rapid (weave d w)}

def decode (w : Index S d) : Domain →L[ℝ] V := Scale.operator w.property

/-- The family already covers every countable collection before
the equations are imposed, using finite-energy codes. -/
theorem represent (hd : DenseRange d) (y : ℕ → V) :
    ∃ w : Index S d, ∀ j, ∃ z, finite z ∧ decode S d w z = y j := by
  choose w hw hh using fun j => S.scaled_choice hd j (y j)
  have ha := weave_rapid hw
  refine ⟨⟨w,ha⟩,fun j => ?_⟩
  obtain ⟨c,hc,ht⟩ := hh j
  refine ⟨c⁻¹ • blockCode j,(finite_block j).smul _,?_⟩
  change Scale.operator ha (c⁻¹ • blockCode j) = _
  rw [map_smul,evaluate ha j _ ht,inv_smul_smul₀ hc]

end Series
end Heat.Flows
