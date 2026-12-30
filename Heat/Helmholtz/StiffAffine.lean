module

public import Heat.Helmholtz.StiffSeventh

@[expose] public section

/-! A drift correction for homogeneous harmonic displacements. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Line (terms)
variable {C : Fin 3 → germs o} {H V : germs o} {η : ℝ}


def frozen (C : Fin 3 → germs o) (i : Fin 3) :=
  Null.const o (evaluate o (C i))

def affine (C : Fin 3 → germs o) := ∑ i, frozen C i * Wave.delta o i

def speed (C : Fin 3 → germs o) (H : germs o) := terms (frozen C) (Line.grad H)

def corrected (C : Fin 3 → germs o) (η : ℝ) (H : germs o) :=
  H + Null.const o (η/2) * (affine C * H)

lemma affine_zero (C : Fin 3 → germs o) : affine C ∈ vanish o 0 :=
  sum_mem (fun i _ => Ideal.mul_mem_left _ _ (Wave.delta_zero _ i))

lemma affine_grad (C : Fin 3 → germs o) : Line.grad (affine C) = frozen C := by
  funext j
  simp [Line.grad,affine,frozen,Line.diff_sum,diff_mul,Wave.delta_diff]

lemma affine_lap (C : Fin 3 → germs o) : Line.lap (affine C) = 0 := by
  rw [Recovery.trace_sum,affine_grad]
  simp only [Line.grad,frozen,diff_const,Finset.sum_const_zero]

lemma fixed_lap (c : ℝ) (H : germs o) :
    Line.lap (Null.const o c * H) = Null.const o c * Line.lap H := by
  simp only [Line.lap,diff_mul,diff_const,zero_mul,zero_add,mul_add]

lemma speed_lap (C : Fin 3 → germs o) (hh : Line.lap H = 0) : Line.lap (speed C H) = 0 := by
  rw [speed,terms,Line.lap_sum]
  simp only [frozen,fixed_lap,Line.grad,Line.lap_diff,hh,Line.diff_zero,mul_zero,
    Finset.sum_const_zero]

lemma corrected_lap (C : Fin 3 → germs o) (η : ℝ) (hh : Line.lap H = 0) :
    Line.lap (corrected C η H) = Null.const o η * speed C H := by
  rw [corrected,Line.lap_add,hh,zero_add,fixed_lap,Recovery.lap_mul,hh,affine_lap,
    affine_grad,mul_zero,zero_mul,zero_add,zero_add,←mul_assoc,←map_ofNat (Null.const o) 2,
    ←map_mul,div_mul_cancel₀ _ (by norm_num)]
  rfl

lemma corrected_order (C : Fin 3 → germs o) (η : ℝ) (hh : H ∈ vanish o n) :
    corrected C η H - H ∈ vanish o (n+1) := by
  rw [corrected,add_sub_cancel_left]
  rw [mul_comm (affine C)]
  exact Ideal.mul_mem_left _ _ (Line.product_order hh (affine_zero C))

end Stiff

end Heat.Helmholtz.Rational
