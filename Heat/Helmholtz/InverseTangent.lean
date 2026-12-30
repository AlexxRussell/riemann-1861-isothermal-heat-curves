module

public import Heat.Helmholtz.InverseTracks

@[expose] public section

/-! A double zero of a complex linear form on the projective null conic is its own polar line. Real nonzero linear forms cut transversely. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {z : ℂ} {q : Direction} {T : Point → Point}

def cut (q : Direction) := ∑ i, C (q i) * coord i

def imb (u : Point) : Direction := fun i => u i

lemma eval_cut (q : Direction) (z : ℂ) : (cut q).eval z = q ⬝ᵥ direction (some z) := by
  change evalRingHom z (∑ i, C (q i) * coord i) = _
  simp only [map_sum,coe_evalRingHom,eval_mul,eval_C,dotProduct,direction,
    Function.comp_apply,finite_spot]

lemma deriv_cut (q : Direction) (z : ℂ) :
    (cut q).derivative.eval z = q 2 - z * (q 0 - Complex.I * q 1) := by
  simp [cut,Fin.sum_univ_three,coord]
  ring

lemma tangent_cut (h : (cut q).eval z = 0) (hd : (cut q).derivative.eval z = 0) :
    ∃ c : ℂ, q = c • direction (some z) := by
  rw [eval_cut,direction_some] at h
  simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val] at h
  rw [deriv_cut] at hd
  refine ⟨q 0 - Complex.I*q 1,?_⟩
  rw [direction_some]
  funext i
  fin_cases i <;> simp
  · linear_combination h - z*hd
  · linear_combination -Complex.I * h + Complex.I * z * hd +
      q 1 * Complex.I_sq
  linear_combination hd

lemma imb_dot (u v : Point) : imb u ⬝ᵥ imb v = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [imb,dotProduct]

lemma spur_simple (ht : T p ≠ 0) (hz : (spur T p).eval z = 0) :
    (spur T p).derivative.eval z ≠ 0 := by
  intro hd
  obtain ⟨c,hc⟩ := tangent_cut (q := imb (T p)) hz hd
  have he := imb_dot (T p) (T p)
  rw [hc,smul_dotProduct,dotProduct_smul,(direction_isotropic _).2,smul_zero,smul_zero] at he
  exact (dot_pos ht).ne' (Complex.ofReal_eq_zero.mp he.symm)

end Heat.Helmholtz.Invertible
