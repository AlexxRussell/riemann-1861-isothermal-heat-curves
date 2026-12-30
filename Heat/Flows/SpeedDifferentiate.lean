module

public import Heat.Flows.SpeedScaling

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {a' b' c' l' : K}

lemma Scaling.differentiate_linear (h : Scaling T D u p) (hp : Second T u p (D p) a b c)
    (hx : First T u p x a' b') : Second T u p (D x) (b'*a) (b'*b) (b'*c) := by
  obtain ⟨q,s,hq,hs,rfl⟩ := hx
  have hh := ((h.derivative hq).second.add (hp.scale hs)).add
    ((First.label T u p).mul (h.derivative hs))
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,← add_assoc]
  simpa only [zero_add,add_zero,mul_zero] using hh

lemma Scaling.differentiate (h : Scaling T D u p) (hp : Second T u p (D p) a b c)
    (hx : Second T u p x a' b' c') :
    Third T u p (D x) (a*b') (a*(2*c')+b*b') (b*(2*c')+c*b') (c*(2*c')) := by
  obtain ⟨q,s,t,hq,hs,ht,rfl⟩ := hx
  have h₁ := (h.derivative hq).second.add ((h.derivative hs).mul (First.label T u p))
  have h₂ := h₁.third.add ((First.label T u p).mul (First.label T u p) |>.mul
    (h.derivative ht))
  have h₃ := h₂.add (hp.mul (show First T u p (s+(2*t)*p) b' (2*c') from
    ⟨_,_,hs,(Reg.two T u).mul ht,rfl⟩))
  rw [show D (q+s*p+t*p^2) = D q + D s * p + p*p*D t + D p*(s+2*t*p) by
    simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul]
    ring]
  simpa only [zero_add,add_zero,mul_zero,zero_mul] using h₃

end Speed
end Heat.Flows
