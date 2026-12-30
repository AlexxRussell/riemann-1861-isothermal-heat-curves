module

public import Heat.Flows.FocalEvolution

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {g q : K}

namespace Base.Mode
variable (h : P.Mode g q c x)
include h

lemma dd : P.D (P.D x) = -c*P.D x := by
  have hd := h.constraint
  unfold Base.error at hd
  linear_combination hd

lemma R : P.error (P.R x) c = -P.R c*P.D x := by
  rw [P.error_R _ _ h.basic,h.constraint,map_zero]
  ring

lemma RR : P.error (P.R (P.R x)) c =
    -P.R (P.R c)*P.D x-2*P.R c*P.D (P.R x) := by
  rw [P.error_R _ _ (P.preserveR _ h.basic),h.R,Derivation.leibniz,map_neg,
    smul_eq_mul,smul_eq_mul,P.comm _ h.basic]
  ring

lemma D : P.error (P.D x) c = -P.D c*P.D x := by
  rw [P.error_D,h.constraint,map_zero]
  ring

lemma linear :
    P.error g c * P.R x + 2*P.shear g c*P.D (P.R x) + P.remainder g c q * P.D x = 0 := by
  have he := h.next
  rw [Base.evolution,P.error_add,P.error_add,P.error_mul,P.error_mul,h.R,h.RR,h.D,h.dd] at he
  unfold Base.shear Base.remainder
  linear_combination he

variable (k₁ : P.Mode g q c y)
include k₁

lemma first : P.error g c*P.jac x y + 2*P.shear g c * P.jet x y = 0 := by
  unfold Base.jac Base.jet
  linear_combination P.D y*h.linear - P.D x*k₁.linear

lemma jac_D : P.D (P.jac x y) = P.jet x y - c*P.jac x y := by
  simp only [Base.jac,Base.jet,map_sub,Derivation.leibniz,smul_eq_mul,h.dd,k₁.dd]
  ring

lemma jet_D : P.D (P.jet x y) = -2*c*P.jet x y := by
  have hx := h.R
  have hy := k₁.R
  unfold Base.error at hx hy
  simp only [Base.jet,map_sub,Derivation.leibniz,smul_eq_mul,h.dd,k₁.dd]
  linear_combination P.D y*hx - P.D x*hy

end Base.Mode

end Focal
end Heat.Flows
