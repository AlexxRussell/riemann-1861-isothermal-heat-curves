module

public import Heat.Helmholtz.FibreRealRow

@[expose] public section

/-! Contraction of a null harmonic packet at the two readout slots. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

open MvPolynomial (pderiv)
variable [Fintype J] {v : J → ℝ} {i : Fin 3} {α : Bool → ℝ}

open Conic (Direction Isotropic)
open Ray (Readout Picks Resolves Source Seen Sense unknown controls)
variable {q V : Direction} {R : Readout} {z : ℂ} {D : Source p}

lemma iterate_sense (h : Sense s u x v (n+1) f (Wave.model (p x) q (n+1) z)) :
    Sense s u x v 1 ((d l)^[n] f) (Wave.model (p x) q 1 (z * q l ^ n)) := by
  induction n generalizing z f with
  | zero => rw [pow_zero,mul_one];exact h
  | succ n ih =>
    have hh := h.grad l
    rw [Line.grad,Wave.model_diff] at hh
    rw [pow_succ',←mul_assoc]
    exact ih hh

lemma contraction (h : Sense s u x v (n+1+1) (D.modes R.mode)
    (Wave.model (p x) q (n+1+1) z)) (i : Fin 3) (b : Bool) :
    Lead (readAt p) s u x v (d i (controls R D n b))
      (signal R q (z * q R.along ^ n) i b) := by
  have hh := h.grad (if b then R.side else R.along)
  rw [Line.grad,Wave.model_diff] at hh
  have ht := (iterate_sense (l:=R.along) hh).grad i
  rw [Line.grad,Wave.model_diff,Sense,Wave.model,Line.evaluate_const] at ht
  rw [signal,show z * q R.along ^ n * q i * q (if b then R.side else R.along) =
    z * q (if b then R.side else R.along) * q R.along ^ n * q i by ring]
  exact ht

lemma packet_zero (hq : Isotropic q) (hr : Picks R q V)
    {t : Prefix K m → Batch p} (e : Poly (Prefix K m))
    (h : ∀ i, change t x (tip m) (signal R q z i) e = 0)
    (b : Bool) (he : readAt p x (applyAt t (pderiv (tip _ b) e)) ≠ 0) : z = 0 := by
  rcases stop hq hr (A:=readAt p x (applyAt t (pderiv (tip _ false) e)))
    (B:=readAt p x (applyAt t (pderiv (tip _ true) e))) h with h|h
  · exact h
  cases b
  · exact (he h.1).elim
  exact (he h.2).elim

end Fibre

end Heat.Helmholtz.Rational
