module

public import Heat.Helmholtz.JetDetermine
public import Heat.Helmholtz.RayRecover

@[expose] public section

/-! Normalized Taylor monomials in the centered scalar label. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}


def shift (r : germs o) := r - Null.const o (evaluate o r)

def pulse (r : germs o) (c : ℝ) (n : ℕ) : germs o := match n with
  | 0 => Null.const o c
  | n+1 => Null.const o ((n:ℝ)+1)⁻¹ * (shift r * pulse r c n)

lemma pulse_succ (r : germs o) (c : ℝ) (n : ℕ) :
    pulse r c (n+1) = Null.const o ((n:ℝ)+1)⁻¹ * (shift r * pulse r c n) := by rw [pulse]

lemma pulse_zero (r : germs o) (c : ℝ) : pulse r c 0 = Null.const o c := by rw [pulse]

lemma assemble (r : germs o) (c : ℝ) (n : ℕ) :
    shift r * pulse r c n = Null.const o ((n:ℝ)+1) * pulse r c (n+1) := by
  rw [pulse_succ,←mul_assoc,←map_mul,mul_inv_cancel₀ (by positivity),map_one,one_mul]

lemma start (r : germs o) (c : ℝ) (n : ℕ) :
    evaluate o (pulse r c (n+1)) = 0 := by
  rw [pulse,shift]
  simp

lemma pulse_diff (r : germs o) (c : ℝ) (n : ℕ) (a : Point) :
    diff a (pulse r c (n+1)) = pulse r c n * diff a r := by
  have hd : diff a (shift r) = diff a r := by rw [shift,diff_sub,diff_const,sub_zero]
  induction n with
  | zero =>
    rw [pulse_succ,pulse_zero,diff_mul,diff_const,zero_mul,zero_add,diff_mul,hd,diff_const]
    simp [mul_comm]
  | succ n ih =>
    rw [pulse_succ,diff_mul,diff_const,zero_mul,zero_add,diff_mul,ih,hd,
      ←mul_assoc (shift r),assemble]
    have he : diff a r * pulse r c (n+1) +
        Null.const o ((n:ℝ)+1) * pulse r c (n+1) * diff a r =
        Null.const o ((↑(n+1):ℝ)+1) * (pulse r c (n+1) * diff a r) := by
      simp only [Nat.cast_succ,map_add,map_one]
      ring
    rw [he,←mul_assoc,←map_mul,inv_mul_cancel₀ (by positivity),map_one,one_mul]

lemma pulse_order (r : germs o) (c : ℝ) (n : ℕ) :
    pulse r c (n+1) ∈ vanish o n := by
  induction n with
  | zero => exact Line.zero_jet.mpr (start _ _ _)
  | succ n ih =>
    apply Line.next (start _ _ _)
    intro a
    rw [pulse_diff]
    exact Ideal.mul_mem_right _ _ ih

end Stiff

end Heat.Helmholtz.Rational
