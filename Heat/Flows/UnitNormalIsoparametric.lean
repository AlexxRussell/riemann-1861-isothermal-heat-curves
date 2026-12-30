module

public import Heat.Flows.UnitNormalStable

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

/-- A transnormal first label whose affine chart carries two independent
snapshots stable through two Laplacians is isoparametric. -/
theorem Space.isoparametric [CharZero K] (P : Space K)
    (h₀ : ∀ a b : K, a^2+b^2 = 0 → a = 0 ∧ b = 0)
    {r s H q c x y : K}
    (ho : P.grad r ⬝ᵥ P.grad s = 0) (hr : H^2 * P.speed r = 1) (hs : P.speed s ≠ 0)
    (ls : P.lap s = q+c*P.speed s)
    (tr : P.fibre r s (P.speed r) = 0) (ts : P.fibre r s (P.speed s) ≠ 0)
    (tp : P.fibre r s (P.lap r) = 0) (tq : P.fibre r s q = 0) (tc : P.fibre r s c = 0)
    (hg : P.grad s ⬝ᵥ P.grad (P.speed r) = 0)
    (hx : P.Stable r s x) (hy : P.Stable r s y) (hj : P.determinant r s x y ≠ 0) :
    ∃ v : K, P.grad (P.lap r) = v • P.grad r := by
  let T := P.walk (P.grad r ⨯₃ P.grad s)
  have ht (f : K) : T f = P.fibre r s f := P.walk_apply _ _
  have hv : P.speed r ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hr
    exact zero_ne_one hr
  have to' : P.fibre r s (H^2) = 0 := by
    have he := congrArg T hr
    rw [Derivation.leibniz,ht,ht,tr,smul_zero,zero_add,smul_eq_mul,
      Derivation.map_one_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hv
  have tz : P.fibre r s 0 = 0 := (ht 0).symm.trans (map_zero T)
  let U : Patch K := ⟨P,r,s,H,P.lap r,0,q,c⟩
  have hu : U.Regular := ⟨hr,ho,hs,by simp [U],ls,ts,to',tp,tz,tq,tc⟩
  exact (Patch.radial_speed hu hg).parallel_drift h₀ (mode (U := U) hx) (mode (U := U) hy) (jac hu hj)

end Moving
end Heat.Flows
