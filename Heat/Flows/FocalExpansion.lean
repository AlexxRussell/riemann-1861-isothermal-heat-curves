module

public import Heat.Flows.FocalCorrection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {w m n g e : K} [CharZero K]

omit [CharZero K] in
lemma Factor.amplitude (h : Factor P a t) (v : K)
    (ht : P.T x = 0) (hr : P.R x = -2*a*x) :
    Val P v (t^2*x) (t^2*x) := by
  apply Val.const
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.rt,hr]
    ring
  · rw [Derivation.leibniz,d_sq,h.tt,ht,mul_zero,smul_zero,smul_zero,zero_add]

/-- The transverse drift is a quotient of two combinations of the
principal factors. The data m and n measure variation, and A and B
are the two amplitudes of the corrected Laplacian. -/
structure Expansion (P : Base K) (c t u j m n A B : K) : Prop where
  cm : Val P t m m
  cn : Val P t n n
  ca : Val P t A A
  cb : Val P t B B
  nz : m*u^2+n*t^2 ≠ 0
  law : c*(m*u^2+n*t^2) = A*u^2+B*t^2+j*(m*u^2-n*t^2)

namespace Roots
variable (h : Roots P a b)
include h

theorem expand (hv : Variation P (a+b) (a*b) c w) (hn : P.D a ≠ 0)
    (l : Factor P a t) (r : Factor P b u) :
    ∃ m n A B, Expansion P c t u (P.D u/u-P.D t/t) m n A B := by
  let j := P.D u/u-P.D t/t
  have hj : P.R j = P.D b-P.D a := by unfold j; rw [map_sub,r.rlog,l.rlog]
  have ht : P.T j = 0 := by unfold j; rw [map_sub,r.tlog,l.tlog,sub_zero]
  obtain ⟨z,hz,htz,hrz⟩ := h.linearize hv (h.tw hv hn) l r
  obtain ⟨x,y,hxy,tx,ty,rx,ry⟩ := h.split (hv.normal hrz) htz
  have hc := h.corrected hv hrz hj hxy rx ry
  have htc : P.T (c*z-j*(x-y)) = 0 := by
    simp [Derivation.leibniz,tx,ty,hv.tc,ht,htz]
  obtain ⟨X,Y,hXY,tX,tY,rX,rY⟩ := h.split hc htc
  refine ⟨_,_,_,_,l.amplitude _ tx rx,r.amplitude _ ty ry,l.amplitude _ tX rX,
    r.amplitude _ tY rY,?_,?_⟩
  · rw [show t^2*x*u^2+u^2*y*t^2 = t^2*u^2*z by rw [hxy]; ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ l.nz) (pow_ne_zero _ r.nz)) hz
  · rw [hxy] at hXY
    unfold j at hXY
    linear_combination t^2*u^2*hXY

end Roots

end Focal
end Heat.Flows
