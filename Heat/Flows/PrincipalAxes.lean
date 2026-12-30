module

public import Heat.Flows.PrincipalCoefficients

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Principal

variable [CharZero K]

namespace Adapted
variable {A : Leaf K} (h : Adapted A)
include h

variable {t : K} (ht : t^2*(1+A.s^2) = 1)
include ht

lemma horizontal {x : K} (hx : A.fibre x = 0) :
    A.fibre ((A.F t).P x) = 0 ∧ A.fibre ((A.F t).L x) = 0 := by
  simp only [A.P_apply,A.L_apply,map_add,Derivation.leibniz,smul_eq_mul,map_neg,h.zs,
    h.zt ht,h.stableR _ hx,h.stableD _ hx]
  constructor <;> ring

lemma axes : Axes A.U (turn A.E A.s t) (A.F t) A.N (A.w t) (A.beta t) (A.omega t) := by
  have m := Principal.metric h.metric ht
  have hp := h.p ht
  have hd := h.l ht
  have hn := h.normal ht
  have hv : A.fibre (A.P t A.s) = 0 := (h.horizontal ht h.zs).1
  refine ⟨m,A.first t,A.second t,rfl,hp.r m,?_,?_,?_,?_,?_,hn.r m,hn.d m,hn.n m,
    div_ne_zero (mul_ne_zero h.g (norm ht)) (nz ht),mul_ne_zero (nz ht) h.y,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [zero_smul,add_zero] using hp.d m
  · simpa only [neg_zero,zero_smul,add_zero] using hp.n m
  · simpa only [zero_smul,add_zero] using hd.r m
  · simpa only [zero_smul,add_zero] using hd.d m
  · simpa only [neg_zero,zero_smul,add_zero] using hd.n m
  · rw [A.Z_eq t ht,Leaf.w,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.zt ht,mul_zero,add_zero]
    exact mul_ne_zero (nz ht) h.varying
  · rw [A.Z_eq t ht]
    simp [Leaf.F,Derivation.leibniz,h.a',h.b',h.zs,h.zt ht,hv]
  · rw [A.Z_eq t ht]
    exact h.zs
  · rw [A.Z_eq t ht]
    simp [Leaf.F,Derivation.leibniz_div,Derivation.leibniz,h.g',h.zs,h.zt ht]
  · rw [A.Z_eq t ht]
    simp [Leaf.F,Derivation.leibniz,h.p',h.q',h.zs,h.zt ht]
  · rw [A.Z_eq t ht]
    simp [Leaf.F,Derivation.leibniz,h.p',h.q',h.zs,h.zt ht]
  · rw [A.Z_eq t ht]
    simp [Leaf.omega,Derivation.leibniz_div,Derivation.leibniz,h.o',h.stableD _ h.zs,h.zt ht]
  · rw [A.Z_eq t ht]
    exact fun _ hx => (h.horizontal ht hx).1
  · rw [A.Z_eq t ht]
    exact fun _ hx => (h.horizontal ht hx).2

end Adapted

end Principal
end Developable
end Moving
end Heat.Flows
