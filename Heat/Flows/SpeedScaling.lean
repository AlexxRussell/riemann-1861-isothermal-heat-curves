module

public import Heat.Flows.SpeedDisjoint

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {a' b' c' l' : K}

lemma Second.third (h : Second T u p x a b c) : Third T u p x a b c 0 := by
  obtain ⟨q,s,t,hq,hs,ht,rfl⟩ := h
  exact ⟨q,s,t,0,hq,hs,ht,.zero _ _,by ring⟩

lemma Third.add (h : Third T u p x a b c l) (k : Third T u p y a' b' c' l') :
    Third T u p (x+y) (a+a') (b+b') (c+c') (l+l') := by
  obtain ⟨q,s,t,m,hq,hs,ht,hm,rfl⟩ := h
  obtain ⟨v,w,z,n,hv,hw,hz,hn,rfl⟩ := k
  exact ⟨_,_,_,_,hq.add hv,hs.add hw,ht.add hz,hm.add hn,by ring⟩

structure Scaling (T D : Derivation ℤ K K) (u p : K) : Prop where
  coord : T u = 1
  base : ∀ x, T x = 0 → Reg T u (D x) 0
  small : First T u p (D u) 0 0

lemma Scaling.derivative (h : Scaling T D u p) (hx : Reg T u x a) :
    First T u p (D x) 0 0 := by
  induction hx with
  | basic h₀ => exact (h.base _ h₀).first p
  | param => exact h.small
  | add _ _ ih ik => rw [map_add]; simpa only [add_zero] using ih.add ik
  | mul hx hy ih ik =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    simpa only [mul_zero,add_zero] using (ik.scale hx).add (ih.scale hy)
  | neg _ ih =>
    rw [map_neg]
    simpa only [zero_sub,neg_zero] using ((Reg.zero T u).first p).sub ih

end Speed
end Heat.Flows
