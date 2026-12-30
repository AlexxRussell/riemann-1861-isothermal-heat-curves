module

public import Heat.Helmholtz.InputsMove

@[expose] public section

/-! The distinguished axial derivative is a linear combination with integer coefficients. -/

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

def slant (r : ℤ) (f : Batch p) := d 0 f + (r : Batch p) * d 1 f

lemma shear_first (r : ℤ) (f : germs o) :
    diff (shear r (axis 0)) f = diff (axis 0) f + (r : germs o) * diff (axis 1) f := by
  obtain ⟨F,hF,rfl⟩ := rep f
  rw [←map_intCast (Null.const o) r]
  apply (Null.eq_iff (anaD hF _) ((anaD hF (axis 0)).add
    ((show AnalyticAt ℝ (fun _ : Point => (r:ℝ)) o from analyticAt_const).mul
      (anaD hF (axis 1))))).mpr
  filter_upwards with y
  change fderiv ℝ F y (shear r (axis 0)) =
    fderiv ℝ F y (axis 0) + (r:ℝ) * fderiv ℝ F y (axis 1)
  simp [shear,axis]

lemma shear_else (r : ℤ) (i : Fin 3) (hi : i ≠ 0) : shear r (axis i) = axis i := by
  simp [shear,axis,Ne.symm hi]

def swing (p : Ω → Point) (r : ℤ) : Batch p →+* Batch (shear (-r) ∘ p) where
  toFun f x := move (shear_restore r (p x)) (f x)
  map_one' := funext fun _ => map_one _
  map_zero' := funext fun _ => map_zero _
  map_add' f g := funext fun x => map_add _ (f x) (g x)
  map_mul' f g := funext fun x => map_mul _ (f x) (g x)

lemma swing_first (r : ℤ) (f : Batch p) : d 0 (swing p r f) = swing p r (slant r f) := by
  funext x
  change diff (axis 0) (move (shear_restore r (p x)) (f x)) =
    move (shear_restore r (p x)) (diff (axis 0) (f x) + (r : Batch p) x * diff (axis 1) (f x))
  rw [move_deriv,shear_first,Pi.intCast_apply]

lemma swing_else (r : ℤ) (f : Batch p) (i : Fin 3) (hi : i ≠ 0) :
    d i (swing p r f) = swing p r (d i f) := by
  funext x
  change diff (axis i) (move (shear_restore r (p x)) (f x)) =
    move (shear_restore r (p x)) (diff (axis i) (f x))
  rw [move_deriv,shear_else r i hi]

end Parametric

end Heat.Helmholtz.Rational
