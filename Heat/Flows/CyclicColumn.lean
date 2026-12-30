module

public import Heat.Flows.CyclicObserver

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

variable (e : core ho E ≃ₗ[ℝ] Coeff n)


def column (v : Coeff n) (d : ℕ) (x : Point) : Coeff d :=
  observe (matrix e) ((LinearMap.proj x : Scalar →ₗ[ℝ] ℝ).comp (field e)) d v

lemma column_eq (v : Coeff n) (i : Fin d) :
    (fun x => column e v d x i) = field e ((matrix e^i.val) v) := rfl

def first (c : Coeff d) (hd : 2 ≤ d) (H : Point → Coeff d) (t : ℝ) (x : Point) :=
  evolve (companion c) (H x) t ⟨0,by omega⟩

theorem realization (hc : Recurs (matrix e) v c) (hd : 2 ≤ d) :
    first c hd (column e v d) = flow e v := by
  funext t x
  unfold first column
  rw [← hc.stretch,observe_apply]
  simp only [pow_zero]
  rfl

theorem column_lap (hc : Recurs (matrix e) v c) (hx : x ∈ B) (i : Fin d) :
    laplacian (fun y => column e v d y i) x = companion c (column e v d x) i := by
  rw [column_eq,field_lap _ _ hx]
  unfold column
  rw [← hc.conjugate,observe_apply,commute_step]
  rfl

theorem column_reg (hr : regular (field e v) (field e (matrix e v)) x) (hd : 2 ≤ d) :
    regular (fun y => column e v d y ⟨0,by omega⟩)
      (fun y => column e v d y ⟨1,by omega⟩) x := by
  rw [column_eq,column_eq]
  simp only [pow_zero,pow_one]
  exact hr

end Cyclic
end Heat.Flows
