module

public import Heat.Helmholtz.RationalClass
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

/-! Factorial weights with a summable tail. Their binomial convolution costs only a constant. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

def tailWeight (n : ℕ) := 1 / (((n : ℝ)+1)*(n+2))

def weight (n : ℕ) := (n.factorial : ℝ)*tailWeight n

lemma tail_pos (n : ℕ) : 0 < tailWeight n := by unfold tailWeight; positivity

lemma weight_pos (n : ℕ) : 0 < weight n :=
  mul_pos (by positivity) (tail_pos n)

lemma tail_sum (n : ℕ) : ∑ k ∈ range n, tailWeight k = 1 - 1/((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,tailWeight]
    push_cast
    field_simp
    ring

lemma tail_bound (n : ℕ) : ∑ k ∈ range n, tailWeight k ≤ 1 := by
  rw [tail_sum]
  exact sub_le_self _ (by positivity)

lemma tail_product (m n : ℕ) :
    tailWeight m * tailWeight n ≤ 2*tailWeight (m+n)*(tailWeight m+tailWeight n) := by
  unfold tailWeight
  push_cast
  field_simp
  nlinarith [sq_nonneg ((m:ℝ)-n)]

lemma tail_convolution (n : ℕ) :
    ∑ k ∈ range (n+1), tailWeight k * tailWeight (n-k) ≤ 4*tailWeight n := by
  have ht : ∑ k ∈ range (n+1), tailWeight (n-k) = ∑ k ∈ range (n+1), tailWeight k := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect tailWeight (n+1)
  calc
    _ ≤ ∑ k ∈ range (n+1), 2*tailWeight n*(tailWeight k+tailWeight (n-k)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hk := Nat.le_of_lt_succ (mem_range.mp hi)
      simpa only [Nat.add_sub_of_le hk] using tail_product i (n-i)
    _ ≤ _ := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,ht]
      nlinarith [mul_le_mul_of_nonneg_left (tail_bound (n+1)) (tail_pos n).le]

lemma weight_next (n : ℕ) : weight n ≤ 3*weight (n+1) := by
  simp only [weight,tailWeight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith

lemma weight_le (n : ℕ) : weight n ≤ (n.factorial : ℝ) := by
  apply mul_le_of_le_one_right (by positivity)
  unfold tailWeight
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Realize

end Heat.Helmholtz.Rational
