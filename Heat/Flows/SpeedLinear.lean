module

public import Heat.Flows.SpeedLeading

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {a' b' c' l' : K}

lemma Reg.first (h : Reg T u x a) (p : K) : First T u p x a 0 :=
  ⟨x,0,h,.zero _ _,by ring⟩

lemma First.label (T : Derivation ℤ K K) (u p : K) : First T u p p 0 1 :=
  ⟨0,1,.zero _ _,.one _ _,by ring⟩

lemma First.second (h : First T u p x a b) : Second T u p x a b 0 := by
  obtain ⟨q,s,hq,hs,rfl⟩ := h
  exact ⟨q,s,0,hq,hs,.zero _ _,by ring⟩

lemma First.add (h : First T u p x a b) (k : First T u p y a' b') :
    First T u p (x+y) (a+a') (b+b') := by
  obtain ⟨q,s,hq,hs,rfl⟩ := h
  obtain ⟨v,w,hv,hw,rfl⟩ := k
  exact ⟨_,_,hq.add hv,hs.add hw,by ring⟩

lemma First.sub (h : First T u p x a b) (k : First T u p y a' b') :
    First T u p (x-y) (a-a') (b-b') := by
  obtain ⟨q,s,hq,hs,rfl⟩ := h
  obtain ⟨v,w,hv,hw,rfl⟩ := k
  exact ⟨_,_,hq.sub hv,hs.sub hw,by ring⟩

lemma First.scale (h : First T u p x a b) (k : Reg T u y c) :
    First T u p (y*x) (c*a) (c*b) := by
  obtain ⟨q,s,hq,hs,rfl⟩ := h
  exact ⟨_,_,k.mul hq,k.mul hs,by ring⟩

lemma First.mul (h : First T u p x a b) (k : First T u p y a' b') :
    Second T u p (x*y) (a*a') (a*b'+b*a') (b*b') := by
  obtain ⟨q,s,hq,hs,rfl⟩ := h
  obtain ⟨v,w,hv,hw,rfl⟩ := k
  exact ⟨_,_,_,hq.mul hv,(hq.mul hw).add (hs.mul hv),hs.mul hw,by ring⟩

lemma First.erase (h : First T u p x a b) : First T u p (u*x) 0 0 := by
  simpa using h.scale (Reg.param (u := u))

end Speed
end Heat.Flows
