module

public import Heat.Flows.TranslationODEHeat

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

variable {R : Derivation ℤ K K} {j : K}

theorem Row.alternatives (hf : Row D R j c u w f) (hg : Row D R j c u w g)
    (hs : R f*D g - R g*D f ≠ 0) (h : Balance D c u) (hc : D c = 0)
    (hj : D j = 2*j) (hn : j ≠ 0) :
    D u = c ∨ (D u = 0 ∧ u = -c ∧ c ≠ 0) := by
  have hp := affine_sub (affine_mul hf.first hg.affine) (affine_mul hg.first hf.affine)
  have ha := affine_sub (affine_mul hf.second hg.affine) (affine_mul hg.second hf.affine)
  have hb := affine_sub (affine_mul hf.stable hg.affine) (affine_mul hg.stable hf.affine)
  have hw := affine_mul hp hc
  rw [mul_comm _ c] at hw
  exact h.dichotomy hc (reciprocal hj hn) (inv_ne_zero hn) hp hs
    (affine_sub hw ha) (affine_sub hb ha) (pair_equation hf hg rfl rfl rfl hn)

end TranslationODE
end Heat.Flows
