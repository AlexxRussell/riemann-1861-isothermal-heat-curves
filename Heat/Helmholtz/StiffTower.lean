module

public import Heat.Helmholtz.StiffBlank

@[expose] public section

/-! Two reduced traces cost only two extra profile derivatives at fixed spatial order. -/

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


lemma vertical (h : Visible s D k) (hv : Lead (readAt p) s u x v (D.X k) α)
    (hn : n ≤ 4) (hm : m ≤ 2) (he : m < n) (hj : j+n+m ≤ k) :
    Graded s u x v m n (D.X j) (signal (D.r x) k α j) := by
  induction m generalizing n j with
  | zero => exact displacement h hv hn hj
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨displacement h hv hn (by omega),?_⟩
      change Graded s u x v m n (lap (D.X j)) (Line.lap (signal (D.r x) k α j))
      rw [D.lap_chain,signal_lap _ _ (by omega)]
      have ha := ih (j:=j+2) (n:=n) (by omega) (by omega) (by omega) (by omega)
      have hb := ih (j:=j+1) (n:=n) (by omega) (by omega) (by omega) (by omega)
      have h₁ := ha.prod (shrink (metric h) (by omega) (by omega) (by omega)) (by omega)
      have h₂ := hb.prod (shrink (drift_blank h) (by omega) (by omega) (by omega)) (by omega)
      simpa only [mul_zero,add_zero,Bundle.kinetic,lap] using h₁.add h₂

lemma lap_lower (h : F ∈ vanish o (n+2)) : Line.lap F ∈ vanish o n := by
  rw [Recovery.trace_sum]
  exact sum_mem (fun i _ => Line.lower (Line.lower h (axis i)) (axis i))

lemma flat {V : germs (p x)} (h : Graded s u x v m n f V) (he : m ≤ n)
    (hv : V ∈ vanish (p x) (n+m)) : Graded s u x v m n f 0 := by
  induction m generalizing n f V with
  | zero =>
    exact h.now.change (by rw [sub_zero];exact hv)
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨h.now.change (by rw [sub_zero];exact Line.restrict hv (by omega)),?_⟩
      rw [Ray.trace_zero]
      exact ih h.next (by omega) (lap_lower (Line.restrict hv (by omega)))

lemma still_profile (h : Visible s D k) (hv : Lead (readAt p) s u x v (D.X k) α)
    (hn : n ≤ 4) (hm : m ≤ 2) (he : m < n) (hj : j+n+m < k) :
    Graded s u x v m n (D.X j) 0 :=
  flat (vertical h hv hn hm he hj.le) he.le (signal_order _ _ (by omega))

end Stiff

end Heat.Helmholtz.Rational
