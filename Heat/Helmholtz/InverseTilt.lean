module

public import Heat.Helmholtz.InverseBalance

@[expose] public section

/-! Linear factors in the translated reciprocal chart. Tangency is detected by the discriminant of the quadratic. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

variable {p : Point} {G : Fin 3 → germs p} {s : Sheet G}
  {a z b : ℂ} {q u v w : Direction}


def tilt (a : ℂ) (q : Direction) : RingC := turn a 2 (cut q)

lemma tilt_eval (a z : ℂ) (q : Direction) :
    (tilt a q).eval z = q ⬝ᵥ pole a z := by
  rw [tilt,turn_at (n := 1) a z (cut_bound q),pole,dotProduct_smul,smul_eq_mul,pow_one]
  congr 1
  simp only [cut,←smul_eq_C_mul,map_sum,map_smul,direction,dotProduct,
    Function.comp_apply,smul_eq_mul]

lemma tilt_poly (a : ℂ) (q : Direction) :
    tilt a q =
    C ((q 0 + Complex.I*q 1)/2) * Polynomial.X^2 +
      C (q 2) * (1+C a * Polynomial.X) * Polynomial.X -
      C ((q 0 - Complex.I*q 1)/2) * (1+C a * Polynomial.X)^2 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro z hz
  have hn : z ≠ 0 := hz.2
  change (tilt a q).eval z = _
  rw [tilt_eval,pole,slot,amp,ite_eq_right hn,ite_eq_right hn,direction_some,dotProduct_smul,smul_eq_mul]
  simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val,
    eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_C,eval_one]
  field_simp
  ring

lemma tilt_discriminant (a z : ℂ) (q : Direction) :
    ((tilt a q).derivative.eval z)^2 -
      2 * (tilt a q).eval z * (tilt a q).derivative.derivative.eval z = q ⬝ᵥ q := by
  rw [tilt_poly]
  simp [derivative_mul,pow_two,dotProduct,Fin.sum_univ_three]
  linear_combination -(q 1)^2 * Complex.I_sq

lemma tilt_simple (hz : (tilt a q).eval z = 0)
    (ht : q ⬝ᵥ w = 0) (hw : w ⬝ᵥ pole a z ≠ 0) (hn : q ≠ 0) :
    (tilt a q).derivative.eval z ≠ 0 := by
  intro hd
  have hh := tilt_discriminant a z q
  rw [hz,hd] at hh
  have hi : Isotropic q := ⟨hn,by simpa using hh.symm⟩
  rw [tilt_eval] at hz
  obtain ⟨c,hc,he⟩ := null_parallel hi (pole_null a z) hz
  rw [he,smul_dotProduct,smul_eq_mul,dotProduct_comm] at ht
  exact mul_ne_zero hc hw ht

end Heat.Helmholtz.Invertible
