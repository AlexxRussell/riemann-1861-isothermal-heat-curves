module

public import Heat.Flows.MinimalLevelHarmonic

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
namespace Chain
variable {S : Frame K} {x : K} {P : Table K} {a b c d : Slice K}
  [CharZero K] (h : Chain S x P a b c d) (hl : P.l = 0)
include h hl

local notation "Y" => Geometry.scale S (x^2) 2 0

lemma zero_G : G S x = 0 := by
  have hm := (h.model hl).exponent
  have he : G S x = x^4*(Y).g := by
    change x^8*S.L = x^4*((x^2)^2*S.L)
    ring
  apply h.toSystem.spectral
  rw [he,Derivation.leibniz,smul_eq_mul,smul_eq_mul,fourth,h.toSystem.toHyp.ex]
  change x^4*(Y).E (Y).g+(Y).g*(4*x^3*x) = _
  rw [hm]
  ring

lemma no_intercept : P.g₃ = 0 ∧ P.g₄ = 0 := by
  have H := h.toSystem
  have he := h.zero_G hl
  rw [H.curvature_sum,Table.gsum,Table.g₂,hl] at he
  obtain ⟨ht,hz,_⟩ := H.toHyp.compare5 H.cg₃ H.cg₄ H.cg₅ H.cg₆ H.cg₇ H.cg₈
    (by
      apply mul_left_cancel₀ (pow_ne_zero 3 H.toHyp.nz)
      linear_combination he)
  exact ⟨ht,hz⟩

theorem exclude : False := by
  obtain ⟨ht,hz⟩ := h.no_intercept hl
  rw [Table.g₃,hl] at ht
  rw [Table.g₄,hl] at hz
  exact h.nontrivial hl (by linear_combination ht) (by linear_combination hz)

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
