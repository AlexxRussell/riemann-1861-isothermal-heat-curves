module

public import Heat.Flows.PoleRemove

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


namespace Pole
variable {P : Model K} {δ : Derivation ℤ K K}
    {p x y u v k a b c d f g s q w t : K}

variable [CharZero K]

omit [CharZero K] in
lemma normalized (h : Equations P) (hx : Line P x) (hn : P.δ x ≠ 0) :
    P.δ (x/P.δ x) = 1 ∧ P.T (x/P.δ x) = 0 := by
  refine ⟨?_,by simp [Derivation.leibniz_div,hx.base,h.tδ hx.base]⟩
  have he := congrArg P.δ (div_mul_cancel₀ x hn)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx.two,mul_zero,zero_add] at he
  exact mul_left_cancel₀ hn (he.trans (mul_one _).symm)

lemma numerator (h : Equations P) (hx : Line P x) (hn : P.δ x ≠ 0) (hy : P.T y = 0)
    (hb : RegularBalance P y) (hd : Quartic P.δ (x^2*y)) :
    P.δ (P.δ (P.δ y)) = 0 := by
  obtain ⟨hp,ht⟩ := normalized h hx hn
  have hq : Quartic P.δ ((x/P.δ x)^2*y) := by
    rw [show (x/P.δ x)^2*y = (P.δ x)⁻¹^2*(x^2*y) by ring]
    exact hd.scale (by simp [Derivation.leibniz_inv,hx.two])
  obtain ⟨c,d,f,hc,he,hf,hw⟩ := remove h hp ht hy hb hq
  rw [hw]
  exact quadratic hp hc he hf

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
