module

public import Heat.Helmholtz.RecoveryPlus

@[expose] public section

/-! The first possible nonzero vertical coefficient is a scalar. Multiplication by a germ acts on it by evaluation at the seed. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

def prior (V : Vec p) : ℕ → Ideal (germs p)
  | 0 => ⊤
  | n+1 => strand V n

def step (V : Vec p) : germs p →+ germs p :=
  ⟨⟨walk V,walk_zero V⟩,walk_add V⟩

def level (V : Vec p) : ℕ → germs p →+ ℝ
  | 0 => (evaluate p).toAddMonoidHom
  | n+1 => (level V n).comp (step V)

lemma level_zero (V : Vec p) (f : germs p) : level V 0 f = evaluate p f := rfl

lemma level_succ (V : Vec p) (n : ℕ) (f : germs p) :
    level V (n+1) f = level V n (walk V f) := rfl

lemma prior_le (V : Vec p) (n : ℕ) : strand V n ≤ prior V n := by
  cases n with
  | zero => exact le_top
  | succ n => exact fun _ h => (strand_succ.mp h).1

lemma prior_walk (h : f ∈ strand V n) : walk V f ∈ prior V n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n => exact (strand_succ.mp h).2

lemma level_eq (h : f ∈ strand V n) : level V n f = 0 := by
  induction n generalizing f with
  | zero => exact strand_zero.mp h
  | succ n ih => exact ih (strand_succ.mp h).2

lemma level_mem (h : f ∈ prior V n) (hl : level V n f = 0) : f ∈ strand V n := by
  induction n generalizing f with
  | zero => exact strand_zero.mpr hl
  | succ n ih => exact strand_succ.mpr ⟨h,ih (prior_walk h) hl⟩

lemma level_mul (h : f ∈ prior V n) (g : germs p) :
    level V n (g*f) = evaluate p g * level V n f := by
  induction n generalizing f with
  | zero => exact map_mul (evaluate p) _ _
  | succ n ih =>
    rw [level_succ,walk_mul,map_add,level_eq ((strand V n).mul_mem_left _ h),zero_add,
      ih (prior_walk h),level_succ]

end Heat.Helmholtz.Recovery
