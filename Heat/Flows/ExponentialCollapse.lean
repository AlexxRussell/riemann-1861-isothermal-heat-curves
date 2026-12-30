module

public import Heat.Flows.ExponentialRemoval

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


namespace Proportion

open TranslationODE

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable (h : Equations P)
include h

variable [CharZero K]

theorem collapse (hi : P.i = 0) : P.L = P.x^2 := by
  obtain ⟨X,hx,hn,ha⟩ := h.short_zero hi
  have he : P.x = intercept P P.l := by
    have hh := h.dl
    rw [h.residue hi] at hh
    unfold intercept
    linear_combination -hh/2
  have hl := ha.rational hx hn
  have hr : Fraction P.δ P.x := he.symm ▸ ha.intercept hx hn
  have hd : Fraction P.δ (P.D P.x) := by rw [he]; exact h.D_intercept ha hx hn
  have hm : P.Γ = -(P.δ (P.l*P.x)+P.D P.x+2*P.x)/2 := by
    linear_combination h.moment hi/2
  have hg : Fraction P.δ P.Γ := by
    rw [hm]
    exact (((((hl.mul hr).derivative.add hd).add
      ((Fraction.two _).mul hr))).neg).div (Fraction.two _)
  have hz := hg.eigen (d_two _) two_ne_zero (h.eigen hi)
  rw [h.potential hi] at hz
  exact sub_eq_zero.mp hz

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
