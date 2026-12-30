module

public import Heat.Flows.ShearWeightConnection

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

lemma remove {a b : K} {n : ℕ} (ha : Coeff S a) (hb : Bound S x n b)
    (he : a+x*b = 0) : a = 0 ∧ b = 0 := by
  have hi := h.at_zero (hb.origin ha) he
  rw [hi,zero_add] at he
  exact ⟨hi,(mul_eq_zero.mp he).resolve_left h.nz⟩

lemma compare5 {a₀ a₁ a₂ a₃ a₄ a₅ : K}
    (h₀ : Coeff S a₀) (h₁ : Coeff S a₁) (h₂ : Coeff S a₂)
    (h₃ : Coeff S a₃) (h₄ : Coeff S a₄) (h₅ : Coeff S a₅)
    (he : a₀+a₁*x+a₂*x^2+a₃*x^3+a₄*x^4+a₅*x^5 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0
    ∧ a₅ = 0 := by
  have p₅ : Bound S x 0 a₅ := .base h₅
  have p₄ := Bound.more h₄ p₅
  have p₃ := Bound.more h₃ p₄
  have p₂ := Bound.more h₂ p₃
  have p₁ := Bound.more h₁ p₂
  have H : a₀+x*(a₁+x*(a₂+x*(a₃+x*(a₄+x*(a₅))))) = 0 := by
    linear_combination he
  obtain ⟨e₀,H⟩ := h.remove h₀ p₁ H
  obtain ⟨e₁,H⟩ := h.remove h₁ p₂ H
  obtain ⟨e₂,H⟩ := h.remove h₂ p₃ H
  obtain ⟨e₃,H⟩ := h.remove h₃ p₄ H
  obtain ⟨e₄,H⟩ := h.remove h₄ p₅ H
  exact ⟨e₀,e₁,e₂,e₃,e₄,H⟩

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
