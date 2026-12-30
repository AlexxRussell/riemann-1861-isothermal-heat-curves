module

public import Heat.Flows.DevelopableSnapshot

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable [CharZero K]

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

/-- A pair of independent heat snapshots singles out a parallel unit
translation. Its derivative preserves every function constant on fibres. -/
theorem parallel (hx : HeatJet U F N w x) (hy : HeatJet U F N w y)
    (hn : F.P x*F.L y ≠ F.P y*F.L x) :
    E.d ⬝ᵥ E.d = 1 ∧ (∀ i j, U.dir i (E.d j) = 0) ∧
    ∀ f, Z F N w f = 0 → Z F N w (U.walk E.d f) = 0 := by
  have h := H.laws (x := x) (y := y) ⟨hx.value,hy.value,hn⟩
  obtain ⟨h₁,h₂⟩ := H.heat hx
  obtain ⟨h₃,h₄⟩ := H.heat hy
  obtain ⟨ha,hq⟩ := h.rigidity h₁ h₃ h₂ h₄ hn
  refine ⟨by rw [H.metric.dd,inv_one],?_,by rw [H.second]; exact H.stableL⟩
  intro i j
  have hp : act F.P E.d = 0 := by rw [H.pl,ha,neg_zero,zero_smul]
  have hl : act F.L E.d = 0 := by rw [H.ll,H.straight,neg_zero,zero_smul]
  have ht : act N E.d = 0 := by rw [H.nl,H.rotation,zero_mul,neg_zero,hq,zero_smul,zero_smul,add_zero]
  have hd : U.grad (E.d j) = 0 := by
    rw [H.metric.reconstruct (U.grad (E.d j)),dotProduct_comm _ E.r,dotProduct_comm _ E.d,
      dotProduct_comm _ E.t,← U.walk_apply,← U.walk_apply,← U.walk_apply,H.first,H.second,H.normal]
    change E.lin (act F.P E.d j/1) (act F.L E.d j*1) (act N E.d j*1) = 0
    simp [hp,hl,ht,Triad.lin]
  exact congrFun hd i

end Axes

end Developable
end Moving
end Heat.Flows
