module

public import Heat.Flows.CyclicWitness
public import Heat.Flows.HeatVector
public import Heat.Flows.FixedSignal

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

open Thermal
variable {H : Point → Coeff n} {c : Coeff n} {t : ℝ}


lemma dir_linear (h : DifferentiableAt ℝ H x) (L : Coeff n →L[ℝ] ℝ) (i : Fin 3) :
    coordinate i (L ∘ H) x = L (dir i H x) := by
  have hd := L.hasFDerivAt.comp x h.hasFDerivAt
  rw [coordinate,(partial_at hd.differentiableAt i).deriv,hd.fderiv]
  rfl

lemma trace_linear (h : ContDiffAt ℝ 2 H x) (L : Coeff n →L[ℝ] ℝ) :
    laplacian (L ∘ H) x = L (traceLap H x) := by
  have h₁ (i : Fin 3) : coordinate i (L ∘ H) =ᶠ[𝓝 x] L ∘ dir i H :=
    (h.eventually (by decide)).mono (fun _ hx => dir_linear (hx.differentiableAt (by decide)) L i)
  have hd (i : Fin 3) : DifferentiableAt ℝ (dir i H) x :=
    ((h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have h₂ (i : Fin 3) := (coord_congr (h₁ i) i).trans (dir_linear (hd i) L i)
  simp only [laplacian,Pi.add_apply,traceLap,h₂,map_add]

structure ColumnOn (B : Set Point) (E : Point → Point → Prop) (A : Coeff n →L[ℝ] Coeff n)
    (H : Point → Coeff n) : Prop where
  smooth : ∀ x ∈ B, ContDiffAt ℝ 2 H x
  basic : ∀ x ∈ B, ∀ y ∈ B, E x y → H x = H y
  equation : ∀ y ∈ B, ∀ i, laplacian (fun z => H z i) y = A (H y) i

lemma ColumnOn.trace (h : ColumnOn B E A H) (hx : x ∈ B) :
    traceLap H x = A (H x) := by
  funext i
  exact (trace_linear (h.smooth x hx) (ContinuousLinearMap.proj i)).symm.trans
    (h.equation _ hx i)

def mode (A : Coeff n →L[ℝ] Coeff n) (H : Point → Coeff n) (i : Fin n)
    (t : ℝ) (x : Point) := evolve A (H x) t i

end Cyclic
end Heat.Flows
