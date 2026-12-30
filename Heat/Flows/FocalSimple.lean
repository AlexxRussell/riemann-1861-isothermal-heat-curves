module

public import Heat.Flows.FocalDerivatives

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {g : K} [CharZero K]

namespace Base.Compatible
variable (h : P.Compatible g c)
include h

lemma leading (hr : P.R t = 1) (ht : P.T t = 0) (hc : Val P t (t*c) k)
    (hb : Val P t (t^2*P.shear g c) b) (he : Val P t (t^3*P.error g c) a) :
    2*b*(-3*P.D t*a + k*a) = a*(a+2*(-2*P.D t*b)) := by
  have h₁ := ((Val.two P t).mul hb).mul ((he.d3 hr ht).add (hc.mul he))
  have h₂ := he.mul (he.add ((Val.two P t).mul (hb.d2 hr ht)))
  apply sub_eq_zero.mp
  apply (h₁.sub h₂).vanish hr
  unfold Base.Compatible at h
  linear_combination t^6*h

set_option maxHeartbeats 400000 in
lemma simple (hr : P.R t = 1) (ht : P.T t = 0) (hg : Val P t (t*g) 1)
    (hc : Val P t (t*c) k) :
    (2*P.D t-k)*P.D t*k*(2*k-3*P.D t) = 0 := by
  have hd : Val P t (t^2*P.D g) (-(P.D t)) := by simpa using hg.d1 hr ht
  have hb : Val P t (t^2*P.shear g c) (k-P.D t) := by
    unfold Base.shear
    exact (hd.sub (hc.r1 hr)).congr (by ring) (by ring)
  have he : Val P t (t^3*P.error g c) ((2*P.D t-k)*P.D t) := by
    unfold Base.error
    exact ((hd.d2 hr ht).add (hc.mul hd)).congr (by ring) (by ring)
  linear_combination h.leading hr ht hc hb he

theorem simple_impossible (hr : P.R t = 1) (ht : P.T t = 0)
    (hg : Val P t (t*g) 1) (hc : Val P t (t*c) k)
    (hk : k = P.D t ∨ k = -P.D t) : P.D t = 0 := by
  have he := h.simple hr ht hg hc
  rcases hk with rfl|rfl
  · apply eq_zero_of_pow_eq_zero (n := 4)
    linear_combination -he
  · apply eq_zero_of_pow_eq_zero (n := 4)
    linear_combination he/15

end Base.Compatible

end Focal
end Heat.Flows
