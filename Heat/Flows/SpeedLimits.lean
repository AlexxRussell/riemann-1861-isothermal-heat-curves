module

public import Heat.Flows.SpeedStable

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

/-- Polynomial expressions in u over the constants of T, paired
with the value obtained by setting u to zero. -/
inductive Reg (T : Derivation ℤ K K) (u : K) : K → K → Prop
  | basic {x : K} (h : T x = 0) : Reg T u x x
  | param : Reg T u u 0
  | add {x y a b : K} : Reg T u x a → Reg T u y b → Reg T u (x+y) (a+b)
  | mul {x y a b : K} : Reg T u x a → Reg T u y b → Reg T u (x*y) (a*b)
  | neg {x a : K} : Reg T u x a → Reg T u (-x) (-a)

lemma Reg.sub (hx : Reg T u x a) (hy : Reg T u y b) : Reg T u (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Reg.decompose (h : Reg T u x a) (hu : T u = 1) :
    T a = 0 ∧ ∃ y, FiniteOrder T y ∧ x = a + u*y := by
  have hf : FiniteOrder T u := .next (.const (by rw [hu,Derivation.map_one_eq_zero]))
  induction h with
  | basic h => exact ⟨h,0,.zero,by ring⟩
  | param => exact ⟨map_zero T,1,.const (Derivation.map_one_eq_zero T),by ring⟩
  | add _ _ ih ik =>
    obtain ⟨ha,y,hy,rfl⟩ := ih
    obtain ⟨hb,z,hz,rfl⟩ := ik
    exact ⟨by rw [map_add,ha,hb,zero_add],y+z,hy.add hz,by ring⟩
  | @mul x y a b _ _ ih ik =>
    obtain ⟨ha,v,hv,rfl⟩ := ih
    obtain ⟨hb,w,hw,rfl⟩ := ik
    exact ⟨by rw [Derivation.leibniz,ha,hb,smul_zero,smul_zero,zero_add],
      a*w + b*v + u*v*w,(((FiniteOrder.const ha).mul hw).add
        ((FiniteOrder.const hb).mul hv)).add ((hf.mul hv).mul hw),by ring⟩
  | neg _ ih =>
    obtain ⟨ha,v,hv,rfl⟩ := ih
    exact ⟨by rw [map_neg,ha,neg_zero],-v,hv.neg,by ring⟩

lemma Reg.vanish [CharZero K] (h : Reg T u x a) (hu : T u = 1) (hx : x = 0) : a = 0 := by
  obtain ⟨ha,y,hy,he⟩ := h.decompose hu
  exact hy.cancel hu ha (he.symm.trans hx)

end Speed
end Heat.Flows
