module

public import Heat.Flows.ShearComparison

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

namespace Cubic

variable {δ : Derivation ℤ K K}
  {n m b d w x y z p q r s : K}

omit [CharZero K] in
lemma RankOne.shift (h : RankOne n m b d w x y z p q r s) (c : K) :
    RankOne n m b d (w-c*n) (x-c*m) (y-c*b) (z-c*d)
      (p-2*c*w+c^2*n) (q-2*c*x+c^2*m) (r-2*c*y+c^2*b) (s-2*c*z+c^2*d) := by
  constructor
  · linear_combination h.zero
  · linear_combination h.one
  · linear_combination h.two
  · linear_combination h.three
  · linear_combination h.four
  · linear_combination h.five
  linear_combination h.six

omit [CharZero K] in
lemma RankOne.reduce (h : RankOne n m b d w x y z p q r s)
    {c : K} (hn : n ≠ 0) (hw : w = c*n) :
    ∃ r s, RankOne n m b d 0 (x-c*m) (y-c*b) (z-c*d) 0 0 r s := by
  have hh := h.shift c
  rw [sub_eq_zero.mpr hw] at hh
  have he := hh.zero
  simp only [zero_pow (by decide : 2 ≠ 0)] at he
  rw [(mul_eq_zero.mp he.symm).resolve_left hn] at hh
  have hf := hh.one
  rw [mul_zero,zero_mul,mul_zero,add_zero] at hf
  rw [(mul_eq_zero.mp hf.symm).resolve_left hn] at hh
  exact ⟨_,_,hh⟩

end Cubic

end Shear
end Moving
end Heat.Flows
