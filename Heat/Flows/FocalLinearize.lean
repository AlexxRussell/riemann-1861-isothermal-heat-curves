module

public import Heat.Flows.FocalOffset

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
namespace Roots
variable (h : Roots P a b)
include h

lemma linearize (hv : Variation P (a+b) (a*b) c w)
    (ht : P.T w = 0) (l : Factor P a t) (r : Factor P b u) :
    ∃ z, z ≠ 0 ∧ P.T z = 0 ∧ P.R z = w*z := by
  by_cases he : w + 2*b = 0
  · refine ⟨u⁻¹^2,pow_ne_zero _ (inv_ne_zero r.nz),?_,?_⟩
    · simp [Derivation.leibniz_inv,r.tt]
    · rw [d_sq,Derivation.leibniz_inv,smul_eq_mul,r.rt]
      have := r.nz
      field_simp
      linear_combination -he
  have hn : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm h.ne)
  have hz : (w+2*b)*t^2 ≠ 0 := mul_ne_zero he (pow_ne_zero _ l.nz)
  refine ⟨(b-a)/((w+2*b)*t^2),div_ne_zero hn hz,?_,?_⟩
  · simp [Derivation.leibniz_div,Derivation.leibniz,h.ta,h.tb,ht,l.tt,d_two]
  have h₁ : P.R (b-a) = -(a+b)*(b-a) := by
    rw [map_sub,h.ra,h.rb]
    ring
  have h₂ : P.R ((w+2*b)*t^2) = -(w+a+b)*((w+2*b)*t^2) := by
    simp only [Derivation.leibniz,map_add,d_two,d_sq,smul_eq_mul,h.rb,hv.riccati,l.rt]
    ring
  rw [Derivation.leibniz_div,h₁,h₂,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have := l.nz
  field_simp
  ring

end Roots

end Focal
end Heat.Flows
