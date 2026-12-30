module

public import Heat.Helmholtz.RealizePolynomial

@[expose] public section

/-! Finite generation gives one exponential rate for all generators and all derivative orders. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

lemma bound_step (hM : 1 ≤ M) (hC : 0 ≤ C) (hB : 3*C ≤ B) (k : ℕ) :
    bound C B k ≤ bound M B (k+1) := by
  have hB₀ : 0 ≤ B := le_trans (by positivity) hB
  have hCB : 3*C ≤ M*B := hB.trans (le_mul_of_one_le_left hB₀ hM)
  calc
    _ ≤ C*B^k*(3*weight (k+1)) :=
      mul_le_mul_of_nonneg_left (weight_next _) (by positivity)
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hCB
        (show 0 ≤ B^k*weight (k+1) from mul_nonneg (pow_nonneg hB₀ _) (weight_pos _).le) using 1
      · ring
      rw [bound,pow_succ]
      ring

lemma total {K : Type*} [Fintype K] (q : K → ℝ) (hq : ∀ i, 0 ≤ q i) :
    1 ≤ 1 + ∑ i, q i ∧ ∀ i, q i ≤ 1 + ∑ i, q i := by
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ => hq i)
  intro i
  exact (single_le_sum (f:=q) (fun j _ => hq j) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem Generates.uniform [Fintype I] (hg : Generates s) (E : Space A) :
    ∃ M B : ℝ, 1 ≤ M ∧ 1 ≤ B ∧ ∀ n i, Bounded E n M B (s i) := by
  let u (i : I) := 2*‖E.χ (s i)‖
  let M := 1+∑ i, u i
  obtain ⟨hM,h₀⟩ := total u (fun i => by unfold u; positivity)
  have hD (q : Fin 3 × I) := hg.bound E (M:=M) (zero_le_one.trans hM) (E.D q.1 (s q.2))
  choose C hC hD using hD
  let B := 1+∑ q, 3*C q
  obtain ⟨hB,h₁⟩ := total (fun q => 3*C q) (fun q => mul_nonneg (by norm_num) (hC _))
  have hv (i : I) : ‖E.χ (s i)‖ ≤ Realize.bound M B 0 := by
    have hi : 2*‖E.χ (s i)‖ ≤ M := h₀ i
    simp only [Realize.bound,pow_zero,weight,Nat.factorial_zero,Nat.cast_one,tailWeight,Nat.cast_zero]
    linarith
  refine ⟨M,B,hM,hB,?_⟩
  intro n
  induction n with
  | zero =>
    intro i w hw
    have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    rw [he]
    exact hv i
  | succ n ih =>
    intro i w hw
    cases w with
    | nil => exact hv i
    | cons j w =>
      exact (hD (j,i) n B (zero_le_one.trans hB) ih w (Nat.le_of_succ_le_succ hw)).trans
        (bound_step hM (hC (j,i)) (h₁ (j,i)) _)

end Realize

end Heat.Helmholtz.Rational
