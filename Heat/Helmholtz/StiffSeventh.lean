module

public import Heat.Helmholtz.StiffEnergy

@[expose] public section

/-! The seventh profile derivative is already rational in the fourth and sixth jets. -/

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


lemma signal_forced {r : germs o} (hr : evaluate o (ScalarJet.kinetic r) ≠ 0)
    (hv : signal r (j+1) α j ∈ vanish o 1) : α = 0 := by
  by_contra ha
  have he (i : Fin 3) : evaluate o (Line.grad r i) = 0 := by
    have ht := Line.eval_zero (Line.lower hv (axis i))
    rw [signal_diff _ _ (Nat.lt_succ_self _),map_mul,signal_top] at ht
    exact (mul_eq_zero.mp ht).resolve_left ha
  apply hr
  simp only [ScalarJet.kinetic,Fin.sum_univ_three,map_add,map_pow,he]
  norm_num

lemma signal_seven {r : germs o} (hr : evaluate o (ScalarJet.kinetic r) ≠ 0)
    (hv : Line.lap (Line.lap (ScalarJet.kinetic r * signal r 7 α 2)) ∈ vanish o 1) : α = 0 := by
  have ht := signal_traces (n:=1) (m:=2) (k:=7) (j:=2) r α (ScalarJet.kinetic r) (by decide)
  have he := sub_mem hv ht
  rw [Function.iterate_succ_apply,Function.iterate_one,sub_sub_cancel] at he
  apply signal_forced (j:=6) hr
  have hu : IsUnit (ScalarJet.kinetic r * ScalarJet.kinetic r ^ 2) :=
    Recovery.unit (by rw [map_mul,map_pow];exact mul_ne_zero hr (pow_ne_zero _ hr))
  exact Recovery.cancel hu he

lemma probe_seven (h : Visible s D 7) (hv : Probe (readAt p) s u x v)
    (ha : Lead (readAt p) s u x v (D.X 7) α) : α = 0 := by
  have hb : Graded s u x v 2 3 D.b 0 := Ray.lift_eigen h.other D.wave h.nu _
  have he := residual (n:=3) h ha (by decide) (by decide) (by decide) hb (metric h)
  rw [mul_zero,mul_zero,add_zero,sub_zero,mul_comm,D.kinetic] at he
  exact signal_seven (D.field x).regular (consequence hv he).2.2

theorem seventh [Finite I] (h : Visible s D 7) : Known (readAt p) s (D.X 7) := by
  apply reconstruct (u:=fun _ : Unit => D.X 7) _ ()
  intro y w hw
  funext a
  exact probe_seven h hw (Lead.variable (u:=fun _ : Unit => D.X 7) a)

end Stiff

end Heat.Helmholtz.Rational
