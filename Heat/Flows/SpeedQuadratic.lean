module

public import Heat.Flows.SpeedLinear

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {a' b' c' l' : K}

lemma Second.add (h : Second T u p x a b c) (k : Second T u p y a' b' c') :
    Second T u p (x+y) (a+a') (b+b') (c+c') := by
  obtain ⟨q,s,t,hq,hs,ht,rfl⟩ := h
  obtain ⟨v,w,z,hv,hw,hz,rfl⟩ := k
  exact ⟨_,_,_,hq.add hv,hs.add hw,ht.add hz,by ring⟩

lemma Second.sub (h : Second T u p x a b c) (k : Second T u p y a' b' c') :
    Second T u p (x-y) (a-a') (b-b') (c-c') := by
  obtain ⟨q,s,t,hq,hs,ht,rfl⟩ := h
  obtain ⟨v,w,z,hv,hw,hz,rfl⟩ := k
  exact ⟨_,_,_,hq.sub hv,hs.sub hw,ht.sub hz,by ring⟩

lemma Second.scale (h : Second T u p x a b c) (k : Reg T u y l) :
    Second T u p (y*x) (l*a) (l*b) (l*c) := by
  obtain ⟨q,s,t,hq,hs,ht,rfl⟩ := h
  exact ⟨_,_,_,k.mul hq,k.mul hs,k.mul ht,by ring⟩

lemma Second.erase (h : Second T u p x a b c) : Second T u p (u*x) 0 0 0 := by
  simpa using h.scale (Reg.param (u := u))

lemma Second.mul (h : Second T u p x a b c) (k : First T u p y a' b') :
    Third T u p (x*y) (a*a') (a*b'+b*a') (b*b'+c*a') (c*b') := by
  obtain ⟨q,s,t,hq,hs,ht,rfl⟩ := h
  obtain ⟨v,w,hv,hw,rfl⟩ := k
  exact ⟨_,_,_,_,hq.mul hv,(hq.mul hw).add (hs.mul hv),(hs.mul hw).add (ht.mul hv),
    ht.mul hw,by ring⟩

end Speed
end Heat.Flows
