module

public import Heat.Flows.ShearScalingSystem

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Exceptional
lemma Bound.spectrum {S : Frame K} {x y : K} {n : ℕ} [CharZero K]
    (h : Hyp S x) (hy : Bound S x n y) {k : ℕ} (hk : n < k)
    (he : E S y = k*y) : y = 0 := by
  induction hy generalizing k with
  | @base a ha =>
    rw [ha.fixed] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
  | @more n a y ha hy ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hb := hy.origin ha
      have hc := h.origin_E hb
      rw [ha.fixed,he] at hc
      have hi := hc.unique ((EulerRoot.Value.nat _).mul hb) h.ex h.nz
      have hz := (mul_eq_zero.mp hi.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [hz,zero_add] at he ⊢
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ex] at he
      have hj : E S y = (k : K)*y := by
        apply mul_left_cancel₀ h.nz
        push_cast at he
        linear_combination he
      rw [ih (by omega) hj,mul_zero]

end Exceptional
end Shear
end Moving
end Heat.Flows
