module

public import Heat.Helmholtz.RayPolyDiff

@[expose] public section

/-! A marked simple root is determined to all available differential orders by its value. -/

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


lemma Firm.advance (h : Firm s u x v n Y) (hp : Stable s u x v (m+2) P)
    (hr : RegularQ (valueC (formal P) Y)) (hz : valueC P Y = 0)
    (he : n ≤ m+1) : Firm s u x v (n+1) Y := by
  have hd (i : Fin 3) : Firm s u x v n (partialC i Y) := by
    apply ((hp.derive.le (by omega : n ≤ m+2)).eval h).cancel hr
    convert (((hp.grad i).le he).eval h).neg using 1
    funext y
    have he' : (P y).eval (Y y) = 0 := congrFun hz y
    have hc := chain (axis i) (P y) (Y y)
    rw [he',map_zero] at hc
    exact eq_neg_of_add_eq_zero_right hc.symm
  exact ⟨.pos (.up h.real.base fun i => (hd i).real.same),
    .pos (.up h.imag.base fun i => (hd i).imag.same)⟩

lemma lift_root (h : Firm s u x v 0 Y) (hp : Stable s u x v (n+2) P)
    (hr : RegularQ (valueC (formal P) Y)) (hz : valueC P Y = 0) :
    Firm s u x v (n+2) Y := by
  induction n with
  | zero => exact (h.advance hp hr hz (by decide)).advance hp hr hz le_rfl
  | succ n ih => exact (ih (hp.le (Nat.le_succ _))).advance hp hr hz le_rfl

end Ray

end Heat.Helmholtz.Rational
