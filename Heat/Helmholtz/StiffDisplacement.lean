module

public import Heat.Helmholtz.StiffVisible

@[expose] public section

/-! First variation of the profile chain, including the highest unknown derivative. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

variable {D : Bundle p} {α : ℝ}


lemma displacement (h : Visible s D k) (hv : Lead (readAt p) s u x v (D.X k) α)
    (hn : n ≤ 4) (hj : j+n ≤ k) :
    Sense s u x v n (D.X j) (signal (D.r x) k α j) := by
  induction n generalizing j with
  | zero =>
    rw [Sense]
    change j ≤ k at hj
    rcases Nat.eq_or_lt_of_le hj with he|he
    · change j = k at he
      subst j
      rwa [signal_top]
    rw [signal_zero _ _ he]
    exact (h.profile j he).lead
  | succ n ih =>
    have he : j < k := by omega
    refine ⟨h.profile j he,signal_zero _ _ he,fun i => ?_⟩
    rw [D.chain,Line.grad,signal_diff _ _ he]
    exact (ih (by omega) (j:=j+1) (by omega)).fixed ((h.label.le hn).lower i)

lemma signal_silent (h : Visible s D k) (hn : n ≤ 4) (hj : j+n < k) :
    Sense s u x v n (D.X j) 0 :=
  Ray.silent (h.tower hn hj)

lemma const_grade {μ : Ω → ℝ} (h : Known (readAt p) s (const p μ)) :
    Graded s u x v m n (const p μ) 0 := by
  cases m with
  | zero => exact Ray.silent (Jet.fixed h (d_const _ _) n)
  | succ m =>
    refine ⟨Ray.silent (Jet.fixed h (d_const _ _) n),?_⟩
    rw [Ray.trace_zero]
    have he : lap (const p μ) = 0 := by simp only [lap_sum,d_const,d_zero,Finset.sum_const_zero]
    rw [he]
    exact Graded.zero

lemma silent_product (h : Graded s u x v m n f 0) (k : Graded s u x v m n g 0) (hm : m < n) :
    Graded s u x v m n (f*g) 0 := by
  simpa only [mul_zero,zero_mul,add_zero] using h.prod k hm

end Stiff

end Heat.Helmholtz.Rational
