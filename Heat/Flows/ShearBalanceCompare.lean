module

public import Heat.Flows.ShearBalanceSum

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

lemma compare9 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : K}
    (h₀ : Coeff S a₀) (h₁ : Coeff S a₁) (h₂ : Coeff S a₂)
    (h₃ : Coeff S a₃) (h₄ : Coeff S a₄) (h₅ : Coeff S a₅)
    (h₆ : Coeff S a₆) (h₇ : Coeff S a₇) (h₈ : Coeff S a₈)
    (h₉ : Coeff S a₉)
    (he : a₀+a₁*x+a₂*x^2+a₃*x^3+a₄*x^4+a₅*x^5+a₆*x^6+a₇*x^7+a₈*x^8+a₉*x^9 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0
    ∧ a₅ = 0 ∧ a₆ = 0 ∧ a₇ = 0 ∧ a₈ = 0 ∧ a₉ = 0 := by
  have p₉ : Bound S x 0 a₉ := .base h₉
  have p₈ := Bound.more h₈ p₉
  have p₇ := Bound.more h₇ p₈
  have p₆ := Bound.more h₆ p₇
  have p₅ := Bound.more h₅ p₆
  have p₄ := Bound.more h₄ p₅
  have p₃ := Bound.more h₃ p₄
  have p₂ := Bound.more h₂ p₃
  have p₁ := Bound.more h₁ p₂
  have H : a₀+x*(a₁+x*(a₂+x*(a₃+x*(a₄+x*(a₅+x*(a₆+x*(a₇+x*(a₈+x*(a₉))))))))) = 0 := by
    linear_combination he
  obtain ⟨e₀,H⟩ := h.remove h₀ p₁ H
  obtain ⟨e₁,H⟩ := h.remove h₁ p₂ H
  obtain ⟨e₂,H⟩ := h.remove h₂ p₃ H
  obtain ⟨e₃,H⟩ := h.remove h₃ p₄ H
  obtain ⟨e₄,H⟩ := h.remove h₄ p₅ H
  obtain ⟨e₅,H⟩ := h.remove h₅ p₆ H
  obtain ⟨e₆,H⟩ := h.remove h₆ p₇ H
  obtain ⟨e₇,H⟩ := h.remove h₇ p₈ H
  obtain ⟨e₈,H⟩ := h.remove h₈ p₉ H
  exact ⟨e₀,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,H⟩

end Hyp

namespace System
variable {S : Frame K} {x : K} {P : Table K} [CharZero K] (h : System S x P)
include h

lemma residual :
    P.r4 = 0 ∧ P.r5 = 0 ∧ P.r6 S = 0 ∧ P.r7 S = 0 ∧ P.r8 S = 0 := by
  obtain ⟨_,e₄,e₅,e₆,e₇,e₈,_⟩ := h.toHyp.compare9 h.cr3 h.cr4 h.cr5 h.cr6
    h.cr7 h.cr8 h.cr9 h.cr10 h.cr11 h.cr12 h.sum
  exact ⟨e₄,e₅,e₆,e₇,e₈⟩

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
