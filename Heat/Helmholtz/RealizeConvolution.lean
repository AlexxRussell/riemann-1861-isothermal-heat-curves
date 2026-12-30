module

public import Heat.Helmholtz.RealizeWeight

@[expose] public section

/-! A recurrence for the majorant of a product of any two iterated derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

def conv (n : ℕ) (A L : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ)*A i*L (n-i)

lemma conv_zero (A L : ℕ → ℝ) : conv 0 A L = A 0*L 0 := by simp [conv]

lemma conv_succ (n : ℕ) (A L : ℕ → ℝ) :
    conv (n+1) A L = conv n (fun i => A (i+1)) L + conv n A (fun i => L (i+1)) := by
  have hs : conv n A (fun i => L (i+1)) =
      ∑ i ∈ range (n+2), (n.choose i : ℝ)*A i*L (n+1-i) := by
    rw [sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,
      zero_mul,zero_mul,add_zero]
    apply sum_congr rfl
    intro i hi
    rw [show n+1-i=n-i+1 by have := mem_range.mp hi; omega]
  rw [hs,conv,conv,sum_range_succ',sum_range_succ' (fun i => (n.choose i : ℝ)*A i*L (n+1-i)),
    ←add_assoc,←Finset.sum_add_distrib,Nat.choose_zero_right,Nat.choose_zero_right]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
  ring

def bound (C B : ℝ) (n : ℕ) := C * B ^ n * weight n

lemma bound_pos (hC : 0 ≤ C) (hB : 0 ≤ B) (n : ℕ) : 0 ≤ bound C B n :=
  mul_nonneg (mul_nonneg hC (pow_nonneg hB _)) (weight_pos n).le

lemma bound_conv (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (n : ℕ) :
    conv n (bound C B) (bound D B) ≤ bound (4*C*D) B n := by
  have he : conv n (bound C B) (bound D B) =
      C*D*B^n*(n.factorial : ℝ)*∑ k ∈ range (n+1), tailWeight k * tailWeight (n-k) := by
    rw [conv,Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hk := Nat.le_of_lt_succ (mem_range.mp hi)
    have ht : (n.choose i : ℝ)*i.factorial*(n-i).factorial = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    rw [bound,bound,weight,weight,←ht,show B^n=B^i*B^(n-i) by rw [←pow_add,Nat.add_sub_of_le hk]]
    ring
  rw [he,bound,weight]
  convert mul_le_mul_of_nonneg_left (tail_convolution n)
    (show 0 ≤ C*D*B^n*(n.factorial : ℝ) by positivity) using 1
  ring

end Realize

end Heat.Helmholtz.Rational
