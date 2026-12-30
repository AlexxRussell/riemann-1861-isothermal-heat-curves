module

public import Heat.Flows.FactorialBounds
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transport
open Metric
open scoped Interval ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} {C : ℝ → E →L[ℝ] E} {f : ℝ → E}
    {J : Set ℝ} {x y : ℝ} {n : ℕ}


def SmoothAt (f : ℝ → E) (x : ℝ) := ∀ n : ℕ, ContDiffAt ℝ n f x

def Estimate (f : ℝ → E) (x b r : ℝ) (n : ℕ) :=
  ‖iteratedDeriv n f x‖ ≤ b*r^n*n.factorial

lemma leibniz (ha : SmoothAt A x) (hf : SmoothAt f x) (n : ℕ) :
    ‖iteratedDeriv n (fun z => A z (f z)) x‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*‖iteratedDeriv i A x‖*
        ‖iteratedDeriv (n-i) f x‖ := by
  obtain ⟨s,hs,has⟩ := (ha n).contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,hft⟩ := (hf n).contDiffOn le_rfl (by simp)
  obtain ⟨V,hV,ho,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hs ht)
  have hd := ho.uniqueDiffOn (𝕜 := ℝ)
  have he := norm_iteratedFDerivWithin_clm_apply
    (has.mono (hV.trans inter_subset_left)) (hft.mono (hV.trans inter_subset_right))
    hd hx (le_refl (n : ℕ∞ω))
  have ha' (i : ℕ) := iteratedFDerivWithin_eq_iteratedFDeriv hd (ha i) hx
  have hf' (i : ℕ) := iteratedFDerivWithin_eq_iteratedFDeriv hd (hf i) hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hd ((ha n).clm_apply (hf n)) hx] at he
  simpa only [ha',hf',norm_iteratedFDeriv_eq_norm_iteratedDeriv] using he

lemma estimate_apply {a b r : ℝ} (ha : SmoothAt A x) (hf : SmoothAt f x)
    (hA : ∀ i ≤ n, Estimate A x a r i) (hF : ∀ i ≤ n, Estimate f x b r i) :
    ‖iteratedDeriv n (fun z => A z (f z)) x‖ ≤ a*b*r^n*(n+1).factorial := by
  refine (leibniz ha hf n).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), a*b*r^n*n.factorial := by
      apply Finset.sum_le_sum
      intro i hi
      have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hh : (n.choose i : ℝ)*i.factorial*(n-i).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
      have ht : r^i * r^(n-i) = r^n := by rw [← pow_add,Nat.add_sub_of_le h]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hA i h) (Nat.cast_nonneg _))
        (hF (n-i) (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          ((norm_nonneg _).trans (hA i h)))).trans_eq ?_
      linear_combination a*b*r^n*hh + a*b*(n.choose i:ℝ)*i.factorial*(n-i).factorial*ht
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one];ring

end Transport
end Heat.Flows
