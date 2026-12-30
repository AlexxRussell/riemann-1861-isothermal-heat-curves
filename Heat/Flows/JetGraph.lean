module

public import Heat.Flows.JetEquiv
public import Heat.Flows.SeriesFamily

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open scoped RealInnerProductSpace
open Series


/-- Use the graph as a subspace, even if the equivalence relation has
several components or is neither open nor closed. -/
abbrev Graph (B : Set Point) (I : Set ℝ) (E : Point → Point → Prop) :=
  {p : I × B × B // E p.2.1 p.2.2}

theorem tests (B : Set Point) (I : Set ℝ) (E : Point → Point → Prop) :
    ∃ s : Set (Graph B I E), s.Countable ∧ Dense s := exists_countable_dense _

def value (p : I × B) : Ambient B I →L[ℝ] ℝ :=
  ContinuousMap.evalCLM ℝ p ∘L ContinuousLinearMap.proj []

def difference (T : Domain →L[ℝ] Ambient B I) (p : Graph B I E) :
    Domain →L[ℝ] ℝ :=
  (value (p.val.1,p.val.2.1) - value (p.val.1,p.val.2.2)) ∘L T

def restrictions (T : Domain →L[ℝ] Ambient B I) (s : Set (Graph B I E)) :
    Submodule ℝ Domain := ⨅ p : s, (difference T p.val).ker

variable (T : Domain →L[ℝ] Ambient B I) (s : Set (Graph B I E))

theorem restricted_closed : IsClosed (restrictions T s : Set Domain) := by
  rw [restrictions,Submodule.coe_iInf]
  exact isClosed_iInter fun p => (difference T p.val).isClosed_ker

theorem orthogonal (z : Domain) :
    z ∈ restrictions T s ↔ ∀ p ∈ s, ⟪(difference T p).adjoint 1,z⟫ = 0 := by
  rw [restrictions,Submodule.mem_iInf]
  simp only [LinearMap.mem_ker,ContinuousLinearMap.adjoint_inner_left,
    Real.inner_apply,one_mul,Subtype.forall,ContinuousLinearMap.coe_coe]

theorem restrict_iff (hs : Dense s) (z : Domain) :
    z ∈ restrictions T s ↔ ∀ t ∈ I, descends B E (recover (T z []) t) := by
  let g : Graph B I E → ℝ := fun p => T z [] (p.val.1,p.val.2.1) - T z [] (p.val.1,p.val.2.2)
  have hc : Continuous g := ((T z []).continuous.comp (by fun_prop :
    Continuous (fun p : Graph B I E => (p.val.1,p.val.2.1)))).sub
      ((T z []).continuous.comp (by fun_prop))
  rw [restrictions,Submodule.mem_iInf]
  constructor
  · intro hh t ht x hx y hy he
    have hz : s ⊆ {p | g p = 0} := fun p hp => hh ⟨p,hp⟩
    have ha : ∀ p, g p = 0 := fun p =>
      closure_minimal hz (isClosed_eq hc continuous_const) (hs p)
    rw [recover_mem _ ht hx,recover_mem _ ht hy]
    exact sub_eq_zero.mp (ha ⟨(⟨t,ht⟩,⟨x,hx⟩,⟨y,hy⟩),he⟩)
  rintro hh ⟨⟨⟨t,x,y⟩,he⟩,_⟩
  exact sub_eq_zero.mpr ((recover_mem (T z []) t.property x.property).symm.trans
    ((hh _ t.property _ x.property _ y.property he).trans (recover_mem _ t.property y.property)))

end JetSpace
end Heat.Flows
