module

public import Heat.Helmholtz.RayLift

@[expose] public section

/-! The angular derivative of a selected-root column is controlled by the derivative of its scalar input. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open ScalarJet (GA lift solid)
open Heat.Helmholtz.Invertible (Bin cd pd)
variable {Y Z T : ComplexBatch p}

variable {A : Fin 3 → Batch p} {R W : GA (p x)}

open Heat.Helmholtz.Invertible (jet_next)
variable {U : Fin 3 → germs (p x)}


def readCol (k : ℕ) (f : Batch p) (Y : ComplexBatch p) := valueC (col k f) Y

lemma read_next (k : ℕ) (f : Batch p) (Y : ComplexBatch p) :
    readCol (k+1) f Y =
      ∑ i, readCol k (d i f) Y * valueC (coordinate p i) Y := by
  funext y
  rw [Finset.sum_apply]
  exact jet_next _ _ _

lemma Sense.le (h : Sense s u x v n f F) (he : m ≤ n) : Sense s u x v m f F := by
  induction he with
  | refl => exact h
  | step _ ih => exact ih h.down

lemma VerticalChain.jet (k : ℕ)
    (h : VerticalChain s u x v A U (n+1+k) f F)
    (ha : ∀ i, Sense s u x v (n+1+k) (A i) (U i))
    (hj : ∀ i, Jet s (n+1) (A i)) (hu : ∀ i, U i ∈ vanish (p x) (n+1))
    (hy : Firm s u x v (n+2) Y) :
    Lifted s u x v A (n+1) (readCol k f Y) (Invertible.jet k F (Y x)) := by
  induction k generalizing f F with
  | zero =>
    rw [show readCol 0 f Y = raiseReal f by
      funext y
      exact Polynomial.eval_C]
    rw [Invertible.jet,Invertible.column,Polynomial.eval_C]
    exact .of_real (h.finish hu)
  | succ k ih =>
    rw [read_next,jet_next]
    apply Lifted.sum
    intro i
    have he : VerticalChain s u x v A U (n+1+k) (d i f) (Line.grad F i) := by
      rw [show n+1+k = n+k+1 by omega]
      rw [show n+1+(k+1) = n+k+2 by omega] at h ha
      exact h.grad ha i
    have hc := ih he (fun j => (ha j).down)
    have hd := Lifted.up hj ((Stable.coord i).eval hy)
    have hr := hc.mul hd
    rw [mul_zero,add_zero] at hr
    exact hr

end Ray

end Heat.Helmholtz.Rational
