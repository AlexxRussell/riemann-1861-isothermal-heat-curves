module

public import Heat.Helmholtz.RayFirm

@[expose] public section

/-! Finite polynomials in an auxiliary complex variable preserve leading stationarity. -/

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


abbrev Family (p : Ω → Point) := ∀ y, Bin (p y)

def embedC (Y : ComplexBatch p) : Family p := fun y => C (Y y)

def freeX (p : Ω → Point) : Family p := fun _ => Polynomial.X

def valueC (P : Family p) (Y : ComplexBatch p) : ComplexBatch p := fun y => (P y).eval (Y y)

def spatial (i : Fin 3) (P : Family p) : Family p := fun y => pd (axis i) (P y)

def formal (P : Family p) : Family p := fun y => (P y).derivative

inductive Stable (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (n : ℕ) : Family p → Prop where
  | scalar {Y : ComplexBatch p} (h : Firm s u x v n Y) : Stable s u x v n (embedC Y)
  | X : Stable s u x v n (freeX p)
  | add {P Q : Family p} : Stable s u x v n P → Stable s u x v n Q → Stable s u x v n (P+Q)
  | sub {P Q : Family p} : Stable s u x v n P → Stable s u x v n Q → Stable s u x v n (P-Q)
  | mul {P Q : Family p} : Stable s u x v n P → Stable s u x v n Q → Stable s u x v n (P*Q)

lemma Stable.zero : Stable s u x v n 0 := by
  rw [show (0 : Family p) = embedC (0 : ComplexBatch p) by funext y;simp [embedC]]
  exact .scalar .zero

lemma Stable.one : Stable s u x v n 1 := by
  rw [show (1 : Family p) = embedC (1 : ComplexBatch p) by funext y;simp [embedC]]
  exact .scalar .one

lemma Stable.le (h : Stable s u x v n P) (he : m ≤ n) : Stable s u x v m P := by
  induction h with
  | scalar h => exact .scalar (h.le he)
  | X => exact .X
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k

lemma Stable.eval (h : Stable s u x v n P) (k : Firm s u x v n Y) :
    Firm s u x v n (valueC P Y) := by
  induction h with
  | scalar h =>
    convert h using 1
    funext y
    simp [valueC,embedC]
  | X =>
    convert k using 1
    funext y
    simp [valueC,freeX]
  | add _ _ h l =>
    convert h.add l using 1
    funext y
    simp [valueC]
  | sub _ _ h l =>
    convert h.sub l using 1
    funext y
    simp [valueC]
  | mul _ _ h l =>
    convert h.mul l using 1
    funext y
    simp [valueC]

end Ray

end Heat.Helmholtz.Rational
