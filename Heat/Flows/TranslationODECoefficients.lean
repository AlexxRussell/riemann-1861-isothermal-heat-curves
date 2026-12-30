module

public import Heat.Flows.TranslationODEFractions

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

lemma finite_eigen (hp : FiniteOrder D x) (hc : D c = 0) (hn : c ≠ 0)
    (he : D x = c*x) : x = 0 := by
  induction hp with
  | zero => rfl
  | @next x hx ih =>
    have hd := congrArg D he
    rw [Derivation.leibniz,smul_eq_mul,hc,smul_zero,add_zero] at hd
    exact (mul_eq_zero.mp (he.symm.trans (ih hd))).resolve_left hn

/-- A rational function cannot have a nonzero constant logarithmic derivative. -/
theorem Fraction.eigen (hp : Fraction D x) (hc : D c = 0) (hn : c ≠ 0)
    (he : D x = c*x) : x = 0 := by
  obtain ⟨p,hw,hp,hf⟩ := hp
  induction hp with
  | zero => exact (hw rfl).elim
  | @next p hp ih =>
    by_cases hz : D p = 0
    · have ht : D (p*x) = c*(p*x) := by
        rw [Derivation.leibniz,hz,he,smul_eq_mul,smul_zero]; ring
      exact (mul_eq_zero.mp (finite_eigen hf hc hn ht)).resolve_left hw
    apply ih hz
    rw [show D p*x = D (p*x) + -(c*(p*x)) by
      rw [Derivation.leibniz,he,smul_eq_mul,smul_eq_mul]; ring]
    exact hf.derivative.add ((FiniteOrder.const hc).mul hf).neg

lemma Fraction.separate (ha : Fraction D a) (hb : Fraction D b)
    (hn : b ≠ 0) (hc : D c = 0) (hk : c ≠ 0)
    (he : b*D a - a*D b + c*(a*b) = 0) : a = 0 := by
  let y := a/b
  have hy : y*b = a := div_mul_cancel₀ _ hn
  have hd := congrArg D hy
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hd
  have hp : D y = -c*y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination he + b*hd + (c*b-D b)*hy
  have hz := (ha.div hb).eigen (show D (-c) = 0 by rw [map_neg,hc,neg_zero]) (neg_ne_zero.mpr hk) hp
  exact hy.symm.trans (by rw [show y = 0 from hz,zero_mul])

end TranslationODE
end Heat.Flows
