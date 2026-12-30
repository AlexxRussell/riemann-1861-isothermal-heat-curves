module

public import Heat.Flows.RulingParameter

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
variable [CharZero K]
variable {S : Frame K} {a u A B Q C : K}

namespace Tilt

variable {y : K} (p : Tilt S a u A B Q C y)
include p

lemma diff (L : Derivation ℤ K K) (k l : K) (hb : L B = 2*k*B)
    (ht : L (param S) = 2*l*param S) :
    y*L y = (k-l)*(1+y^2) := by
  have h := congrArg L p.relation
  rw [hb,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,Derivation.map_one_eq_zero,
    d_sq,ht,p.relation] at h
  apply mul_left_cancel₀ p.frame.param_ne
  linear_combination -h/2

lemma radial : S.R y = u*B*y := by
  have h := p.diff S.R (S.A/2+a+u*B) (S.A/2+a+u*param S)
    (by rw [p.frame.radial p.roots]; ring)
    (by rw [p.frame.rparam,p.frame.value]; ring)
  rw [p.relation] at h ⊢
  apply mul_left_cancel₀ p.nz
  linear_combination h

lemma vertical_deriv : S.T y = C*u*B*(param S-Q) := by
  have h := p.diff S.T 0 (-S.V)
    (by rw [p.roots.right]; ring)
    (by rw [p.frame.tparam]; ring)
  rw [p.vertical] at h
  rw [p.relation]
  apply mul_left_cancel₀ p.nz
  linear_combination h

lemma transverse : S.D y = -B*(y₁ S a+(param S+B)*(C*u))*y := by
  have h := p.diff S.D (-cross S a u B) (-S.Y)
    (by rw [p.frame.transverse p.roots]; ring)
    (by rw [p.frame.dparam]; ring)
  unfold cross at h
  rw [p.frame.y,(p.frame.trace_drift p.roots).1,p.relation] at h
  rw [p.relation]
  apply mul_left_cancel₀ p.nz
  linear_combination h

end Tilt

end Shear
end Moving
end Heat.Flows
