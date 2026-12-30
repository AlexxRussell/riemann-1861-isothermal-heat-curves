module

public import Heat.Flows.Models
public import Heat.Flows.DiagonalHeat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

variable {f g : Scalar} {B : Set Point}

theorem Nine.realized (h : Nine f g) (hc : IsPreconnected B)
    (hb : Bornology.IsBounded B) (hr : ∀ p ∈ B, regular f g p) : Realized f g B := by
  cases h with
  | diagonal p q _ _ => exact D.realized p q B hr hb
  | cylinders _ _ _ _ d e hu ha _ => exact RealC.realized hu ha d e hr
  | conjugates _ _ d e hu _ => exact ComplexC.realized hu d e hr hb
  | sphere a _ => exact S.realized a hr
  | plane₁ _ _ _ _ k _ _ => exact P.shifted_realized (P.aniso_data k) hc hr
  | plane₂ _ _ _ _ d _ => exact P.shifted_realized (P.parab_data d) hc hr
  | plane₃ _ _ _ _ u v d _ _ he => exact P.shifted_realized (P.tilted_data u v d he) hc hr
  | jordan a => exact J.realized a hr
  | shifts a b _ _ => exact Q.realized a b hr hb
  | harmonic k _ => exact H.realized k hr hb

/-- All nine normal forms on an arbitrary open ball on which the
Jacobian has rank two. There is one polynomial heat witness for all
open time intervals. The single-valuedness assertion applies to *any*
analytic function on the ball constant on each connected fibre arc. -/
theorem Nine.sufficiency (h : Nine f g) (p : Point) (r : ℝ)
    (hr : ∀ x ∈ ball p r, regular f g x) :
    (∀ x ∈ ball p r, arcRank f g (ball p r) x = 2 ∧ globalRank f g (ball p r) x = 2) ∧
    (∃ u, Witness f g (ball p r) u) ∧
    (∀ u : Scalar, AnalyticOnNhd ℝ u (ball p r) → basicOnArcs f g (ball p r) u →
      ∃ F : Labels → ℝ, (∀ q ∈ pair f g '' ball p r, ContDiffAt ℝ 2 F q) ∧
        ∀ x ∈ ball p r, u x = F (pair f g x)) := by
  have hc := convex_physical_ball p r
  have ho := open_ball p r
  refine ⟨fun x hx => h.ranks ho hc.isPreconnected hr hx,
    h.realized hc.isPreconnected (bounded_physical_ball p r) hr,?_⟩
  intro u hu he
  obtain ⟨_,_,hf,hg⟩ := h.data
  exact global_profile ho (fun _ _ => hf.smooth.contDiffAt) (fun _ _ => hg.smooth.contDiffAt)
    hr (fun _ hx => (hu _ hx).contDiffAt)
    (fun _ hx _ hy => descent ho hc hf hg hr hu he hx hy)

end Quadratic
end Heat.Flows
