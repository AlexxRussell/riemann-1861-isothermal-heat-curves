module

public import Heat.Helmholtz.StiffEquation
public import Heat.Helmholtz.StiffThird

@[expose] public section

/-! The residual third trace forces vanishing of the eighth profile perturbation. -/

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

open ScalarJet (coupling weight pivot)
open Line (terms)
variable {A B H V : germs (p x)}


lemma speed_flat (C : Fin 3 → germs o) {H : germs o} (hh : H ∈ vanish o 4) :
    speed C H ∈ vanish o 3 :=
  sum_mem (fun i _ => Ideal.mul_mem_left _ _ (Line.lower hh (axis i)))

lemma corrected_flat (C : Fin 3 → germs o) {H : germs o} (η : ℝ) (hh : H ∈ vanish o 4) :
    corrected C η H ∈ vanish o 4 := by
  have ht := Line.down (corrected_order C η hh)
  have he := add_mem ht hh
  rwa [sub_add_cancel] at he

lemma signal_eight {r A : germs o} (hr : evaluate o (ScalarJet.kinetic r) ≠ 0)
    (ha : evaluate o A ≠ 0)
    (hv : Line.lap (Line.lap (Line.lap (A * signal r 8 α 2))) ∈ vanish o 0) :
    α = 0 := by
  have ht := signal_traces (n:=0) (m:=3) (k:=8) (j:=2) r α A (by decide)
  have he := sub_mem hv ht
  change Line.lap (Line.lap (Line.lap (A * signal r 8 α 2))) -
    (Line.lap (Line.lap (Line.lap (A * signal r 8 α 2))) -
      A * ScalarJet.kinetic r^3 * signal r 8 α 8) ∈ _ at he
  rw [sub_sub_cancel,Line.zero_jet,map_mul,map_mul,map_pow,signal_top] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero ha (pow_ne_zero _ hr))

lemma pivot_nonzero (D : Bundle p) (x : Ω) : evaluate (p x) (D.pivotAt x) ≠ 0 :=
  (ScalarJet.compare_model (D.field x) (D.field x)).pivot

lemma eighth (h : Visible s D 8) (hv : Probe (readAt p) s u x v)
    (ha : Lead (readAt p) s u x v (D.X 8) α) (hr : Sense s u x v 5 D.r H)
    (hh : H ∈ vanish (p x) 4) (hl : Line.lap H = 0) : α = 0 := by
  have hs := (energy_equation h hv ha hr hh hl).twice
  have hh' := lap_lower (n:=0) hs
  rw [Recovery.lap_sub,Recovery.lap_sub,Recovery.lap_sub] at hh'
  have ht := third_trace (speed_flat (D.C x) hh) (speed_lap _ hl)
    (corrected_flat (D.C x) (D.eta x) hh) (corrected_lap _ _ hl) (D.C x)
  apply signal_eight (r:=D.r x) (D.field x).regular (pivot_nonzero D x)
  have he := sub_mem ht hh'
  rwa [sub_sub_cancel] at he

end Stiff

end Heat.Helmholtz.Rational
