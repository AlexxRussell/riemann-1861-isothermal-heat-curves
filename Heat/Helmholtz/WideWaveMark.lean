module

public import Heat.Helmholtz.WideWaveWalk

@[expose] public section

/-! The dual polynomial mark preserves sums and products of analytic germs. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Null (diff)
open Conic (coord coord_degree)
variable {F G a b : germs p} {V W : Fin 3 → germs p}
variable {X Y Z T : Coef}

lemma scalar_add (a b : germs p) : scalar (a+b) = scalar a + scalar b := by
  simp [scalar,Line.ev]

lemma scalar_mul (a b : germs p) : scalar (a*b) = scalar a * scalar b := by
  simp [scalar,Line.ev]

lemma linear_add (V W : Fin 3 → germs p) : linear (V+W) = linear V + linear W := by
  simp only [linear,Pi.add_apply,scalar_add,add_mul,Finset.sum_add_distrib]

lemma linear_smul (a : germs p) (V : Fin 3 → germs p) : linear (a • V) = scalar a * linear V := by
  simp only [linear,Pi.smul_apply,smul_eq_mul,scalar_mul,mul_assoc,Finset.mul_sum]

lemma mark_add (a b : germs p) : mark (a+b) = mark a + mark b := by
  apply TrivSqZeroExt.ext
  · exact scalar_add _ _
  change linear (Line.grad (a+b)) = linear (Line.grad a) + linear (Line.grad b)
  rw [Umbilic.grad_add,linear_add]

lemma mark_mul (a b : germs p) : mark (a*b) = mark a * mark b := by
  apply TrivSqZeroExt.ext
  · exact scalar_mul _ _
  rw [snd_times,snd_mark,snd_mark,snd_mark,fst_mark,fst_mark,Umbilic.grad_mul,
    linear_add,linear_smul,linear_smul]
  ring

lemma coded_add (V W : Fin 3 → germs p) : coded (V+W) = coded V + coded W := by
  simp only [coded,Pi.add_apply,mark_add,add_mul,Finset.sum_add_distrib]

lemma coded_smul (a : germs p) (V : Fin 3 → germs p) : coded (a • V) = mark a * coded V := by
  simp only [coded,Pi.smul_apply,smul_eq_mul,mark_mul,mul_assoc,Finset.mul_sum]

end WideWave

end Heat.Helmholtz.Rational
