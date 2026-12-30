module

public import Heat.Flows.EulerFormExpansion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Exceptional
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma anti {y P t : K} (hy : S.T y = 0) (hp : S.T P = 0)
    (he : E S y-2*y = E S P-2*P+t*x^2) :
    ∃ c, S.T c = 0 ∧ E S c = t ∧ y = P+c*x^2 := by
  let c := (y-P)/x^2
  have hc : c*x^2 = y-P := div_mul_cancel₀ _ (pow_ne_zero _ h.nz)
  have hx := congrArg (E S) hc
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.ex,map_sub] at hx
  refine ⟨c,?_,?_,?_⟩
  · simp [c,Derivation.leibniz_div,hy,hp,h.tx]
  · apply mul_left_cancel₀ (pow_ne_zero 2 h.nz)
    linear_combination he+hx-2*hc
  · rw [hc]; ring

lemma solve {y a b j k l n : K} (hy : S.T y = 0)
    (ha : Coeff S a) (hb : Coeff S b) (hj : Coeff S j)
    (hk : Coeff S k) (hl : Coeff S l) (hn : Coeff S n)
    (he : E S y-2*y =
      (a+x*b)*((j+x*k)-x^4*(l+x*n))-p S x*x^3*(a+x*b)^2) :
    ∃ c, S.T c = 0 ∧ E S c = b*k ∧
      y = primitive x (-(a*j)/2) (-(a*k+b*j)) (-(p S x*a^2))
        (-(a*l+2*p S x*a*b)/2) (-(a*n+b*l+p S x*b^2)/3) (-(b*n)/4)+c*x^2 := by
  have h₂ : Coeff S 2 := ⟨d_two _,d_two _⟩
  have h₃ : Coeff S 3 := by simpa using (Coeff.nat (S := S) 3)
  have h₄ : Coeff S 4 := ⟨d_four _,d_four _⟩
  have h₁ := h.primitive_rule ((ha.mul hj).neg.div h₂) ((ha.mul hk).add (hb.mul hj)).neg
    (h.cp.mul (ha.pow 2)).neg
    (((ha.mul hl).add (((h₂.mul h.cp).mul ha).mul hb)).neg.div h₂)
    ((((ha.mul hn).add (hb.mul hl)).add (h.cp.mul (hb.pow 2))).neg.div h₃)
    ((hb.mul hn).neg.div h₄)
  apply h.anti hy h₁.1
  rw [he,h₁.2]
  ring

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
