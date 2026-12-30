module

public import Heat.Flows.SpeedQuadratic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {a' b' c' l' : K}

/-- Eliminate a common quadratic term by cross multiplication. -/
lemma Second.cancel (h : Second T u p 0 a b c) (k : Second T u p 0 a' b' c') :
    First T u p 0 (c*a'-c'*a) (c*b'-c'*b) := by
  obtain ⟨q,s,t,hq,hs,ht,he⟩ := h
  obtain ⟨v,w,z,hv,hw,hz,hd⟩ := k
  exact ⟨_,_,(ht.mul hv).sub (hz.mul hq),(ht.mul hw).sub (hz.mul hs),
    by linear_combination t*hd - z*he⟩

lemma Second.cancel_cubic (h : Second T u p 0 a b c) (k : Third T u p 0 a' b' c' l') :
    Second T u p 0 (c*a') (c*b'-l'*a) (c*c'-l'*b) := by
  obtain ⟨q,s,t,hq,hs,ht,he⟩ := h
  obtain ⟨v,w,z,m,hv,hw,hz,hm,hd⟩ := k
  exact ⟨_,_,_,ht.mul hv,(ht.mul hw).sub (hm.mul hq),(ht.mul hz).sub (hm.mul hs),
    by linear_combination t*hd - m*p*he⟩

lemma First.resultant [CharZero K] (h : First T u p 0 a b) (k : Second T u p 0 a' b' c')
    (hu : T u = 1) : b^2*a' - a*b*b' + a^2*c' = 0 := by
  obtain ⟨q,s,hq,hs,he⟩ := h
  obtain ⟨v,w,z,hv,hw,hz,hd⟩ := k
  apply ((((hs.sq.mul hv).sub ((hq.mul hs).mul hw)).add (hq.sq.mul hz))).vanish hu
  linear_combination -s^2*hd + (s*w+(s*p-q)*z)*he

end Speed
end Heat.Flows
