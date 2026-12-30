module

public import Heat.Flows.FocalLinearize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {w m n g e : K}

def Base.normal (P : Base K) (g e z : K) :=
  P.R (P.R z)+3*g*P.R z+6*e*z

lemma Variation.normal (hv : Variation P g e c w) (hz : P.R z = w*z) :
    P.normal g e z = 0 := by
  rw [Base.normal,hz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hv.riccati,hz]
  ring

lemma Variation.transport (hv : Variation P g e c w) (hz : P.R z = w*z) :
    P.normal g e (c*z) = -(3*g*P.D g+2*P.R (P.D g))*z-P.D g*P.R z := by
  simp only [Base.normal,Derivation.leibniz,smul_eq_mul,map_add,hz,hv.riccati]
  linear_combination z*hv.law

namespace Roots
variable (h : Roots P a b)
include h

lemma split [CharZero K] (hz : P.normal (a+b) (a*b) z = 0) (ht : P.T z = 0) :
    ∃ x y, z = x+y ∧ P.T x = 0 ∧ P.T y = 0 ∧
      P.R x = -2*a*x ∧ P.R y = -2*b*y := by
  let x := (P.R z+2*b*z)/(2*(b-a))
  have hn := mul_ne_zero (two_ne_zero : (2:K) ≠ 0) (sub_ne_zero.mpr (Ne.symm h.ne))
  have h₀ : x*(2*(b-a)) = P.R z+2*b*z := (div_mul_cancel₀ _ hn)
  have hx : P.T x = 0 := by
    simp [x,Derivation.leibniz_div,Derivation.leibniz,ht,P.preserveR _ ht,h.ta,h.tb,d_two]
  have hr : P.R x = -2*a*x := by
    have he := congrArg P.R h₀
    simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,d_two,h.ra,h.rb] at he
    apply mul_right_cancel₀ hn
    unfold Base.normal at hz
    linear_combination he + hz + (3*a+b)*h₀
  refine ⟨x,z-x,by ring,hx,by rw [map_sub,ht,hx,sub_zero],hr,?_⟩
  rw [map_sub,hr]
  linear_combination -h₀

end Roots

end Focal
end Heat.Flows
