module

public import Heat.Flows.FieldSpace
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}


abbrev Word := List (Fin 3)
abbrev Ambient (B : Set Point) (I : Set ℝ) := Word → C((I × B), ℝ)

open scoped Classical in
def recover {X : Type} [Zero X] [TopologicalSpace X] (F : C((I × B), X)) (t : ℝ) (x : Point) :=
  if h : t ∈ I ∧ x ∈ B then F (⟨t,h.1⟩,⟨x,h.2⟩) else 0

section
variable {X : Type} [Zero X] [TopologicalSpace X]

lemma recover_mem (F : C((I × B), X)) (ht : t ∈ I) (hx : x ∈ B) :
    recover F t x = F (⟨t,ht⟩,⟨x,hx⟩) := dite_eq_left ⟨ht,hx⟩

lemma recover_cont (ho : IsOpen B) (hi : IsOpen I) (F : C((I × B), X))
    (ht : t ∈ I) (hx : x ∈ B) : ContinuousAt (Function.uncurry (recover F)) (t,x) := by
  have h : ContinuousOn (Function.uncurry (recover F)) (I ×ˢ B) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let g : ↥(I ×ˢ B) → I × B := fun y => (⟨y.val.1,y.property.1⟩,⟨y.val.2,y.property.2⟩)
    have hc : Continuous g := by unfold g; fun_prop
    apply (F.continuous.comp hc).congr
    exact fun y => (recover_mem _ y.property.1 y.property.2).symm
  exact h.continuousAt ((hi.prod ho).mem_nhds ⟨ht,hx⟩)

end

def rows : Point →ₗ[ℝ] (Point →L[ℝ] ℝ) where
  toFun v := (dotProductEquiv ℝ (Fin 3) v).toContinuousLinearMap
  map_add' := by intro a b; rw [map_add,map_add]
  map_smul' := by intro c a; rw [map_smul,map_smul]; rfl

lemma rows_apply (v z : Point) : rows v z = v ⬝ᵥ z := rfl

variable (F : Ambient B I) (l : Word)

def spatial : C(I × B, Point →L[ℝ] ℝ) where
  toFun p := rows (fun i => F (i::l) p)
  continuous_toFun := rows.continuous_of_finiteDimensional.comp (continuous_pi fun i => (F (i::l)).continuous)

def temporal : C(I × B, ℝ) where
  toFun p := F (0::0::l) p + F (1::1::l) p + F (2::2::l) p
  continuous_toFun := ((F _).continuous.add (F _).continuous).add (F _).continuous

lemma spatial_cont (ho : IsOpen B) (hi : IsOpen I) (l : Word) :
    Continuous (fun F : Ambient B I => spatial F l) := by
  let : LocallyCompactSpace B := ho.locallyCompactSpace
  let : LocallyCompactSpace I := hi.locallyCompactSpace
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact rows.continuous_of_finiteDimensional.comp (continuous_pi fun i =>
    ((continuous_apply (i::l)).comp continuous_fst).eval continuous_snd)

lemma temporal_cont (l : Word) : Continuous (fun F : Ambient B I => temporal F l) := by
  have hj (j : Word) : Continuous (fun F : Ambient B I => F j) := continuous_apply _
  have he (F : Ambient B I) : temporal F l = F (0::0::l) + F (1::1::l) + F (2::2::l) := by
    apply ContinuousMap.ext
    intro z
    rfl
  simp_rw [he]
  exact ((hj _).add (hj _)).add (hj _)

end JetSpace
end Heat.Flows
