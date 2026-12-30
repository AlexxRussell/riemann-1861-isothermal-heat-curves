module

public import Heat.Helmholtz.StiffTower

@[expose] public section

/-! Successive traces of a displaced profile recover its highest scalar derivative. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}


variable {α : ℝ}

lemma signal_trace (r : germs o) (α : ℝ) (A : germs o) (h : j+n+2 ≤ k) :
    Line.lap (A * signal r k α j) - A * ScalarJet.kinetic r * signal r k α (j+2) ∈
      vanish o n := by
  have hs := signal_order (k:=k) (j:=j) (n:=n) r α (by omega)
  have ht := signal_order (k:=k) (j:=j+1) (n:=n) r α (by omega)
  rw [ScalarJet.trace_mul,signal_lap _ _ (by omega)]
  have hu : (∑ i, 2 * Line.grad A i * Line.grad (signal r k α j) i) ∈ vanish o n := by
    apply sum_mem
    intro i _
    rw [show Line.grad (signal r k α j) i = diff (axis i) (signal r k α j) from rfl,signal_diff _ _ (by omega)]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ht)
  convert add_mem (add_mem (Ideal.mul_mem_left _ (Line.lap A) hs)
    (Ideal.mul_mem_left _ A (Ideal.mul_mem_right (Line.lap r) _ ht))) hu using 1
  ring

lemma lap_iterate {F G : germs o} (h : F-G ∈ vanish o (n+2*m)) :
    Line.lap^[m] F - Line.lap^[m] G ∈ vanish o n := by
  induction m generalizing F G with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    apply ih
    rw [←Recovery.lap_sub]
    exact lap_lower (Line.restrict h (by omega))

lemma signal_traces (r : germs o) (α : ℝ) (A : germs o) (h : j+n+2*m ≤ k) :
    Line.lap^[m] (A * signal r k α j) -
      A * ScalarJet.kinetic r^m * signal r k α (j+2*m) ∈ vanish o n := by
  induction m generalizing A j with
  | zero => simp
  | succ m ih =>
    have hh := lap_iterate (m:=m) (n:=n) (signal_trace (k:=k) (j:=j) r α A (by omega))
    have ht := ih (j:=j+2) (A*ScalarJet.kinetic r) (by omega)
    rw [Function.iterate_succ_apply,pow_succ,show j+2*(m+1)=j+2+2*m by omega,
      show A * (ScalarJet.kinetic r ^ m * ScalarJet.kinetic r) =
        A * ScalarJet.kinetic r * ScalarJet.kinetic r ^ m by ring]
    convert add_mem hh ht using 1
    ring

end Stiff

end Heat.Helmholtz.Rational
