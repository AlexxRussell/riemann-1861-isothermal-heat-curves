module

public import Heat.Flows.FocalSimple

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

lemma double_leading (hr : P.R t = 1) (ht : P.T t = 0) (hc : Val P t (t^2*c) k)
    (hb : Val P t (t^3*P.shear g c) b) (he : Val P t (t^4*P.error g c) a) :
    2*b*(k*a) = 0 := by
  have h₁ := ((Val.two P t).mul hb).mul ((he.d4 hr ht).raised.add (hc.mul he))
  have h₂ := (he.mul (he.add ((Val.two P t).mul (hb.d3 hr ht)))).raised
  rw [← zero_add (k*a),← sub_zero (2*b*_)]
  apply (h₁.sub h₂).vanish hr
  unfold Base.Compatible at h
  linear_combination t^9*h

theorem double_impossible (hr : P.R t = 1) (ht : P.T t = 0)
    (hg : Val P t (t*g) 1) (hc : Val P t (t^2*c) k) (hk : k ≠ 0) : P.D t = 0 := by
  have hd : Val P t (t^2*P.D g) (-(P.D t)) := by simpa using hg.d1 hr ht
  have hb : Val P t (t^3*P.shear g c) (2*k) := by
    unfold Base.shear
    exact (hd.raised.sub (hc.r2 hr)).congr (by ring) (by ring)
  have he : Val P t (t^4*P.error g c) (k * -P.D t) := by
    unfold Base.error
    exact ((hd.d2 hr ht).raised.add (hc.mul hd)).congr (by ring) (by ring)
  by_contra hn
  have h₀ := h.double_leading hr ht hc hb he
  exact (show 2 * (2*k) * (k*(k * -P.D t)) ≠ 0 by
    apply mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hk))
    exact mul_ne_zero hk (mul_ne_zero hk (neg_ne_zero.mpr hn))) h₀

end Base.Compatible

end Focal
end Heat.Flows
