module

public import Heat.Helmholtz.InputsSufficient

@[expose] public section

/-! Undo the shear on each first spatial derivative of any transferred germ. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Null (rep atPoint diff)
variable {z : Point} {A : Scalar} {r : ℤ}

open Realize (Invariant algebra coord invariant_of)
variable {u : I → Batch (shear (-r) ∘ p ∘ ρ)}
  {φ : Transfer u (shear (-r) o)} {U : germs (shear (-r) o)}

def undo (o : Point) (r : ℤ) : germs (shear (-r) o) →+* germs o :=
  move (r:=-r) (z:=o) rfl

lemma undo_first (U : germs (shear (-r) o)) :
    Line.grad (undo o r U) 0 =
      undo o r (Line.grad U 0 - (r : germs _) * Line.grad U 1) := by
  unfold undo Line.grad
  rw [move_deriv,shear_first,Int.cast_neg,neg_mul,←sub_eq_add_neg]

lemma undo_else (U : germs (shear (-r) o)) {i : Fin 3} (hi : i ≠ 0) :
    Line.grad (undo o r U) i = undo o r (Line.grad U i) := by
  unfold undo Line.grad
  rw [move_deriv,shear_else _ _ hi]

lemma undo_adapt (r : ℤ) (f : Batch p) (ρ : Ω' → Ω) (z : Ω') :
    undo (p (ρ z)) r (adapt p ρ r f z) = f (ρ z) :=
  move_twice (shear_restore _ _) rfl _

lemma adapt_zero (f : Batch p) (ρ : Ω' → Ω) (r : ℤ) :
    adapt p ρ r (d 0 f) =
      d 0 (adapt p ρ r f) - (r : Batch _) * d 1 (adapt p ρ r f) := by
  rw [adapt_first,adapt_else _ _ _ _ 1 one_ne_zero,slant,map_add,map_mul,
    map_intCast,add_sub_cancel_right]

lemma int_sends (φ : Transfer a o) (r : ℤ) : Send φ (r : Batch p) (r : germs o) := by
  refine ⟨intCast_mem (algebra a) r,?_⟩
  rw [←map_intCast φ.map]
  exact congrArg φ.map (Subtype.ext (map_intCast (algebra a).subtype r).symm)

lemma undo_grad (h : Send φ (adapt p ρ r f) U) (i : Fin 3) :
    ∃ V, Send φ (adapt p ρ r (d i f)) V ∧
      Line.grad (undo o r U) i = undo o r V := by
  by_cases hi : i = 0
  · subst i
    rw [adapt_zero]
    exact ⟨_,(h.grad 0).sub ((int_sends φ r).mul (h.grad 1)),undo_first U⟩
  rw [←adapt_else p ρ r f i hi]
  exact ⟨_,h.grad i,undo_else U hi⟩

end Parametric

end Heat.Helmholtz.Rational
