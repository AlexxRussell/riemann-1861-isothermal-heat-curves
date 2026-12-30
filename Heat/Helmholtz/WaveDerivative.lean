module

public import Heat.Helmholtz.WaveModel

@[expose] public section

/-! Differentiation lowers the normalized model without a combinatorial factor. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


lemma assemble (p : Point) (w : Direction) (n : ℕ) (c : ℂ) :
    (∑ i, delta p i * model p w n (c*w i)) = ((n:ℝ)+1) • model p w (n+1) c := by
  rw [model,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

lemma model_diff (p : Point) (w : Direction) (n : ℕ) (c : ℂ) (j : Fin 3) :
    diff (axis j) (model p w (n+1) c) = model p w n (c*w j) := by
  induction n generalizing c with
  | zero => simp [model,diff_sum,diff_mul,delta_diff]
  | succ n ih =>
    rw [model,smul_diff,diff_sum]
    simp only [diff_mul,delta_diff,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,ih,mul_right_comm c _ (w j)]
    have hx (x : germs p) : x + ((n:ℝ)+1) • x = ((n:ℝ)+1+1) • x := by
      rw [add_smul ((n:ℝ)+1) (1:ℝ),one_smul,add_comm]
    rw [assemble,hx,smul_smul,Nat.cast_succ,
      inv_mul_cancel₀ (by positivity),one_smul]

lemma model_vanish (p : Point) (w : Direction) (n : ℕ) (c : ℂ) :
    model p w (n+1) c ∈ vanish p n := by
  induction n generalizing c with
  | zero => simp [zero_jet,model,scalar,delta]
  | succ n ih =>
    rw [model]
    apply vanish_smul
    apply Ideal.sum_mem
    intro i _
    simpa only [zero_add] using product_order (delta_zero p i) (ih (c*w i))

lemma model_harmonic (p : Point) (hw : Isotropic w) (n : ℕ) (c : ℂ) :
    Line.lap (model p w (n+1) c) = 0 := by
  cases n with
  | zero => simp only [Line.lap,model_diff,show ∀ a, model p w 0 a = const p a.re from fun _ => rfl,
      diff_const,add_zero]
  | succ n =>
    rw [Line.lap,model_diff,model_diff,model_diff,model_diff,model_diff,model_diff,←model_add,←model_add]
    have he : c*w 0*w 0 + c*w 1*w 1 + c*w 2*w 2 = 0 := by
      have hv := hw.2
      simp only [dotProduct,Fin.sum_univ_three] at hv
      linear_combination c * hv
    rw [he,model_zero]

end Heat.Helmholtz.Wave
