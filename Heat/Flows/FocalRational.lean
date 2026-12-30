module

public import Heat.Flows.FocalBase

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

namespace Val
variable [CharZero K]

lemma ratio (h : Val P t x a) (hr : P.R t = 1) :
    ∃ p q u v, Reg P.R t p u ∧ Reg P.R t q v ∧ v ≠ 0 ∧ x*q = p ∧ a*v = u := by
  induction h with
  | @const a ha _ => exact ⟨a,1,a,1,.basic ha,.one _ _,one_ne_zero,mul_one _,mul_one _⟩
  | param => exact ⟨t,1,0,1,.param,.one _ _,one_ne_zero,mul_one _,mul_one _⟩
  | add _ _ ih ik =>
    obtain ⟨p,q,u,v,hp,hq,hv,rfl,rfl⟩ := ih
    obtain ⟨r,s,w,z,hh,hs,hz,rfl,rfl⟩ := ik
    exact ⟨_,_,_,_,(hp.mul hs).add (hh.mul hq),hq.mul hs,mul_ne_zero hv hz,by ring,by ring⟩
  | mul _ _ ih ik =>
    obtain ⟨p,q,u,v,hp,hq,hv,rfl,rfl⟩ := ih
    obtain ⟨r,s,w,z,hh,hs,hz,rfl,rfl⟩ := ik
    exact ⟨_,_,_,_,hp.mul hh,hq.mul hs,mul_ne_zero hv hz,by ring,by ring⟩
  | neg _ ih =>
    obtain ⟨p,q,u,v,hp,hq,hv,rfl,rfl⟩ := ih
    exact ⟨_,_,_,_,hp.neg,hq,hv,by ring,by ring⟩
  | @inv x a _ ha ih =>
    obtain ⟨p,q,u,v,hp,hq,hv,rfl,rfl⟩ := ih
    have hx : x ≠ 0 := by
      intro e
      exact (mul_ne_zero ha hv) (hp.vanish hr (by rw [e,zero_mul]))
    exact ⟨_,_,_,_,hq,hp,mul_ne_zero ha hv,inv_mul_cancel_left₀ hx _,inv_mul_cancel_left₀ ha _⟩

lemma vanish (h : Val P t x a) (hr : P.R t = 1) (hx : x = 0) : a = 0 := by
  obtain ⟨p,q,u,v,hp,hq,hv,rfl,rfl⟩ := h.ratio hr
  exact (mul_eq_zero.mp (hp.vanish hr (by rw [hx,zero_mul]))).resolve_right hv

end Val

end Focal
end Heat.Flows
