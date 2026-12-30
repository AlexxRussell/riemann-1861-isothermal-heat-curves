module

public import Heat.Flows.MovingDrift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

/-- Exclusion of a varying transverse speed in the radial Laplacian
(Theorem 5.1). The inputs are the two orthogonal coordinate functions and
the basic coefficients in their affine Laplacian laws. The scale H is any
reciprocal square root of the squared speed of r. -/
theorem Space.no_radial_drift [CharZero K] (P : Space K) {r s H p d q c : K}
    (ho : P.grad r ⬝ᵥ P.grad s = 0) (hr : H^2 * P.speed r = 1) (hs : P.speed s ≠ 0)
    (lr : P.lap r = p+d*P.speed s) (ls : P.lap s = q+c*P.speed s)
    (tr : P.fibre r s (P.speed r) = 0) (ts : P.fibre r s (P.speed s) ≠ 0)
    (tp : P.fibre r s p = 0) (td : P.fibre r s d = 0)
    (tq : P.fibre r s q = 0) (tc : P.fibre r s c = 0) : d = 0 := by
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
  let U : Patch K := ⟨P,r,s,H,p,d,q,c⟩
  have hu : U.Regular := ⟨hr,ho,hs,lr,ls,ts,to',tp,td,tq,tc⟩
  exact hu.no_drift

end Moving
end Heat.Flows
