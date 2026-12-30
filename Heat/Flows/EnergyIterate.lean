module

public import Heat.Flows.EnergyLimit

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Energy
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]


namespace Root

/-- The scalar majorant for the iteration
S ↦ (B + S²)/2, where B is the complement of the contraction. -/
def bound : ℕ → ℝ
  | 0 => 0
  | n+1 => (1+bound n ^ 2)/2

theorem bound_pos (n : ℕ) : 0 ≤ bound n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [bound]; positivity

theorem bound_one (n : ℕ) : bound n ≤ 1 := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => rw [bound]; nlinarith [bound_pos n]

theorem increasing : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro n
  rw [bound]
  nlinarith [sq_nonneg (1-bound n)]

variable (B : H →L[ℝ] H)

def step (A : H →L[ℝ] H) := (1/2:ℝ) • (B + A*A)
def approx : ℕ → H →L[ℝ] H
  | 0 => 0
  | n+1 => step B (approx n)

omit [CompleteSpace H] in
lemma op_bound (hb : ‖B‖ ≤ 1) (n : ℕ) : ‖approx B n‖ ≤ bound n := by
  induction n with
  | zero => simp [approx,bound]
  | succ n ih =>
    rw [approx,step,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      bound]
    have hh := (norm_add_le B (approx B n * approx B n)).trans
      (add_le_add hb (norm_mul_le_of_le ih ih))
    linarith

omit [CompleteSpace H] in
lemma step_bound (A C : H →L[ℝ] H) :
    ‖step B A - step B C‖ ≤ 1/2 * (‖A‖ + ‖C‖) * ‖A-C‖ := by
  rw [step,step,←smul_sub,add_sub_add_left_eq_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show A*A-C*C = A*(A-C)+(A-C)*C by
    rw [mul_sub,sub_mul,sub_add_sub_cancel],add_mul,mul_comm ‖C‖]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

omit [CompleteSpace H] in
lemma difference (hb : ‖B‖ ≤ 1) {m n : ℕ} (h : m ≤ n) :
    ‖approx B n - approx B m‖ ≤ bound n - bound m := by
  induction m generalizing n with
  | zero => simpa [approx,bound] using op_bound B hb n
  | succ m ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ n =>
      have hn := Nat.le_of_succ_le_succ h
      simp only [approx,bound]
      apply (step_bound _ _ _).trans
      calc
        _ ≤ 1/2 * (bound n + bound m) * (bound n - bound m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (add_le_add (op_bound B hb n) (op_bound B hb m)) (by norm_num))
              (ih hn) (norm_nonneg _) (by have := bound_pos n; have := bound_pos m; positivity)
        _ = _ := by ring

end Root
end Energy
end Heat.Flows
