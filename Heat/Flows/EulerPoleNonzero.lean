module

public import Heat.Flows.EulerPoleMetric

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
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma root_ne {r : K} (hr : Coeff S r) : x-r ≠ 0 := by
  intro hi
  apply h.nz
  exact h.ex.symm.trans ((congrArg (E S) (sub_eq_zero.mp hi)).trans hr.fixed)

theorem nonzero {r : K} (hr : Coeff S r) (hn : r ≠ 0) (k : Measured S x)
    {m : ℕ} (hi : Integral S x r ((x-r)^m*u S x)) : Integral S x r (u S x) := by
  induction m with
  | zero => simpa only [pow_zero,one_mul] using hi
  | succ m ih =>
    obtain ⟨a,ha⟩ := hi
    have H : Pole S x r (m+1) a := ⟨h,k,hr,Nat.succ_pos _,ha⟩
    have hv := H.velocity
    rw [H.eliminated hn] at hv
    exact ih (hv.lower hr (h.root_ne hr))

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
