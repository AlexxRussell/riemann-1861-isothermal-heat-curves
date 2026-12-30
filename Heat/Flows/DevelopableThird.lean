module

public import Heat.Flows.DevelopableOrder

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable [CharZero K]

namespace Laws

variable {F : Plane K} (h : Laws F)
include h

variable (ha : F.a ≠ 0)
include ha

lemma third_limit :
    Regular F.T F.s (F.s^3*F.G) (F.e+F.c) ∧ Regular F.T F.s (F.s^3*F.B) (-(F.e+F.c)) := by
  have hs : Regular F.T F.s F.s 0 := .param
  have hc := ground h.lc
  have hm := (h.limit_m ha).add hc
  have hr := ((hm.sub (hs.sq.mul hc)).add ((hs.sq.mul hs).mul (h.limit_q ha))).sub
    (hs.sq.mul (h.limit_p ha))
  have ht := (hm.neg.sub (hs.sq.mul hc))
  have hn := h.width
  constructor
  · simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,add_zero] at hr
    convert hr using 1
    unfold Plane.G Plane.c Plane.m
    field_simp
  · simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] at ht
    convert ht using 1
    unfold Plane.B Plane.c Plane.m
    field_simp

lemma third {x : K} (he : F.e+F.c ≠ 0) (hx : F.δ (F.δ x) = 0) (hn : x ≠ 0) :
    test F.δ (F.G*x+2*F.B*F.δ x) ≠ 0 := by
  have hh : F.δ (F.s^3) = 3*F.s^3 := by
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.ds]
    ring
  exact (h.euler ha).pole hh (by simpa using F.T.map_natCast 3)
    (by norm_num) (by norm_num) hx hn (h.third_limit ha).1 (h.third_limit ha).2 he

end Laws

end Developable
end Moving
end Heat.Flows
