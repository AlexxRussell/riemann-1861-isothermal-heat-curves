module

public import Heat.Helmholtz.StiffPulse

@[expose] public section

/-! The Taylor displacement solves the profile chain and its trace exactly below the top order. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}


def signal (r : germs o) (k : ℕ) (α : ℝ) (j : ℕ) :=
  pulse r α (k-j)

lemma signal_top (r : germs o) (k : ℕ) (α : ℝ) : evaluate o (signal r k α k) = α := by
  rw [signal,Nat.sub_self,pulse_zero,Line.evaluate_const]

lemma signal_zero (r : germs o) (α : ℝ) (h : j < k) : evaluate o (signal r k α j) = 0 := by
  rw [signal,show k-j=k-(j+1)+1 by omega]
  exact start _ _ _

lemma signal_diff (r : germs o) (α : ℝ) (h : j < k) (a : Point) :
    diff a (signal r k α j) = signal r k α (j+1) * diff a r := by
  rw [signal,show k-j=k-(j+1)+1 by omega,pulse_diff]
  rfl

lemma chain_lap (r X Y Z : germs o) (h : ∀ a, diff a X = Y * diff a r)
    (g : ∀ a, diff a Y = Z * diff a r) :
    Line.lap X = Z * ScalarJet.kinetic r + Y * Line.lap r := by
  simp only [Line.lap,ScalarJet.kinetic,Line.grad,h,diff_mul,g,Fin.sum_univ_three]
  ring

lemma signal_lap (r : germs o) (α : ℝ) (h : j+2 ≤ k) :
    Line.lap (signal r k α j) = signal r k α (j+2) * ScalarJet.kinetic r +
      signal r k α (j+1) * Line.lap r :=
  chain_lap _ _ _ _ (signal_diff r α (by omega)) (signal_diff r α (by omega))

lemma signal_order (r : germs o) (α : ℝ) (h : j+n < k) : signal r k α j ∈ vanish o n := by
  rw [signal,show k-j=k-(j+1)+1 by omega]
  exact Line.restrict (pulse_order _ _ _) (by omega)

end Stiff

end Heat.Helmholtz.Rational
