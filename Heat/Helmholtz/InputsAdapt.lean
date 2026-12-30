module

public import Heat.Helmholtz.InputsSlant

@[expose] public section

/-! Pull a subfamily back by a shear. Solving for the old derivatives recovers the new derivatives. -/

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

def adapt (p : Ω → Point) (ρ : Ω' → Ω) (r : ℤ) : Batch p →+* Batch (shear (-r) ∘ p ∘ ρ) :=
  (swing (p ∘ ρ) r).comp (pull p ρ)

lemma adapt_value (x : Ω') {ρ : Ω' → Ω} :
    readAt _ x (adapt p ρ r f) = readAt p (ρ x) f :=
  move_value (shear_restore _ _) _

lemma adapt_first (p : Ω → Point) (ρ : Ω' → Ω) (r : ℤ) (f : Batch p) :
    d 0 (adapt p ρ r f) = adapt p ρ r (slant r f) := by
  rw [adapt,RingHom.comp_apply,swing_first,RingHom.comp_apply,slant,slant,
    map_add (pull p ρ),map_mul (pull p ρ),map_intCast (pull p ρ)]
  rfl

lemma adapt_else (p : Ω → Point) (ρ : Ω' → Ω) (r : ℤ) (f : Batch p)
    (i : Fin 3) (hi : i ≠ 0) : d i (adapt p ρ r f) = adapt p ρ r (d i f) :=
  swing_else _ _ _ hi

lemma known_integer (s : I → Batch p) (r : ℤ) :
    Known (readAt p) s (r : Batch p) := by
  rw [←applyAt_C s]
  exact Known.poly _

lemma adapt_deriv {t : I → Batch (shear (-r) ∘ p ∘ ρ)}
    (h : ∀ j, Known (readAt _) t (adapt p ρ r (d j f))) (i : Fin 3) :
    Known (readAt _) t (d i (adapt p ρ r f)) := by
  by_cases hi : i = 0
  · subst i
    rw [adapt_first,slant,map_add,map_mul,map_intCast]
    exact (h 0).add ((known_integer _ _).mul (h 1))
  rw [adapt_else _ _ _ _ _ hi]
  exact h i

end Parametric

end Heat.Helmholtz.Rational
