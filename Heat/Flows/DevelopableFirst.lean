module

public import Heat.Flows.DevelopableDrop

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

variable (he : F.e+F.c = 0)
include he

lemma first_limit :
    Regular F.T F.s (F.s*(F.G-F.b/F.s^2)) (-F.c) ∧
    Regular F.T F.s (F.s*(F.B+F.b/F.s^2)) (-F.c) := by
  have hh := (ground h.lc).neg.add (Regular.param.mul (h.limit_q ha))
  rw [zero_mul,add_zero] at hh
  have hn := h.width
  constructor
  · convert hh using 1
    rw [Plane.G,h.drop he,(h.cancellation ha he).2,Plane.c]
    field_simp
    ring
  · convert (ground h.lc).neg using 1
    rw [Plane.B,h.drop he,Plane.c]
    ring

lemma first {x : K} (hx : F.δ (F.δ x) = 0) (hn : x ≠ 0) :
    test F.δ (F.G*x+2*F.B*F.δ x) ≠ 0 := by
  have h₁ : F.δ (F.b/F.s^2) = -2*(F.b/F.s^2) := by
    have hb : F.δ F.b = 0 := by rw [F.δ_apply,(h.cancellation ha he).1,mul_zero]
    simp only [Derivation.leibniz_div,smul_eq_mul,hb,d_sq,h.ds]
    have hs := h.width
    field_simp
    ring
  have hu := (h.euler ha).pole (t := F.s) (j := 1) (by rw [h.ds,one_mul])
    F.T.map_one_eq_zero (by norm_num) (by norm_num) hx hn (h.first_limit ha he).1
    (h.first_limit ha he).2 (neg_ne_zero.mpr (h.cn ha))
  have hw : F.δ (F.δ (x-2*F.δ x)) = 0 := by
    simp [Derivation.leibniz,d_two,hx]
  rw [show (F.G-F.b/F.s^2)*x+2*(F.B+F.b/F.s^2)*F.δ x =
    (F.G*x+2*F.B*F.δ x)-(F.b/F.s^2)*(x-2*F.δ x) by ring,
    test_sub,test_weighted h₁ hw,sub_zero] at hu
  exact hu

end Laws

end Developable
end Moving
end Heat.Flows
