module

public import Heat.Flows.FocalDescent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

namespace Surface
variable {S : Surface K} {a b : K}

namespace Flat
variable (h : S.Flat)
include h
variable [CharZero K]

/-- A flat parallel frame with two compatible heat profiles has
transversely constant mean curvature. The quadratic extension avoids
a choice of principal directions near a repeated eigenvalue. -/
theorem rigid {L : K → K} (hl : S.P.Laplace S.g S.q S.c S.z L)
    (hc : S.P.Compatible S.g S.c)
    (h₀ : ∀ x y : K, x^2+y^2 = 0 → x = 0 ∧ y = 0) :
    S.P.D S.g = 0 := by
  by_cases hu : S.U = 0
  · obtain ⟨hx,hb⟩ := h₀ _ _ hu
    exact h.umbilic hx hb
  by_cases hs : IsSquare S.U
  · obtain ⟨a,ha⟩ := hs
    have hn : a ≠ 0 := fun he => hu (by rw [ha,he,mul_zero])
    exact h.mean hl hc hn (by rw [sq,ha])
  have : Fact (¬ IsSquare S.U) := ⟨hs⟩
  exact Extension.descend h.tu h.rg h.ru h.tg (h.parallel.variation hl) hc

end Flat
end Surface

end Focal
end Heat.Flows
