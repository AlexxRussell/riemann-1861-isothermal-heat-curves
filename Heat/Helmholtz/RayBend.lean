module

public import Heat.Helmholtz.RayCoord
public import Heat.Helmholtz.RayGraph

@[expose] public section

/-! All directional columns and the bend polynomial have bounded spatial complexity. -/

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

open Polynomial
open Heat.Helmholtz.Invertible (column bend qcoord)
variable {P Q : ∀ y, Bin (p y)}


def col (k : ℕ) (f : Batch p) : Family p := fun y => column k (f y)

lemma stable_col (k : ℕ) (h : Disc s u x v (n+1+k) f) :
    Stable s u x v (n+1) (col k f) := by
  induction k generalizing f with
  | zero => exact Stable.scalar (Firm.lift h)
  | succ k ih =>
    rw [show col (k+1) f = ∑ i, col k (d i f)*coordinate p i by
      funext y
      rw [Finset.sum_apply]
      rfl]
    apply Stable.sum
    intro i
    apply Stable.mul _ (.coord i)
    apply ih
    rw [show n+1+k = n+k+1 by omega]
    rw [show n+1+(k+1) = n+k+2 by omega] at h
    exact h.grad i

def curve (f g : Batch p) : Family p := fun y => bend (f y) (g y)

lemma stable_bend (h : Steady s u x v (n+3) f) (k : Steady s u x v (n+3) g) :
    Stable s u x v (n+1) (curve f g) :=
  ((stable_col (n:=n) 1 (.pos h.down)).mul (stable_col 2 (.pos k))).sub
    ((stable_col 2 (.pos h)).mul (stable_col 1 (.pos k.down)))

def select : Fin 3 → Family p → Family p :=
  ![id,formal,formal ∘ formal]

lemma Stable.select_order (h : Stable s u x v n P) (i : Fin 3) :
    Stable s u x v n (select i P) := by
  fin_cases i
  · exact h
  · exact h.derive
  exact h.derive.derive

def Simple (P : Family p) (Y : ComplexBatch p) :=
  valueC P Y = 0 ∧ RegularQ (valueC (formal P) Y)

lemma simple_stationary (h : Steady s u x v (n+4) f) (k : Steady s u x v (n+4) g)
    (i : Fin 3) (hs : Simple (select i (curve f g)) Y)
    (hb : Known (readAt p) s (re Y)) (hc : Known (readAt p) s (im Y)) :
    Firm s u x v (n+2) Y :=
  lift_root ⟨.of_jet hb,.of_jet hc⟩ ((stable_bend h k).select_order i) hs.2 hs.1

end Ray

end Heat.Helmholtz.Rational
