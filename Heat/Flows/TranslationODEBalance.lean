module

public import Heat.Flows.TranslationODEHighest

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

theorem Balance.pure (h : Balance D c (f+x*g)) (hx : D x = -(2*x)) (hn : x ≠ 0)
    (hc : D c = 0) (hf : Fraction D f) (hg : Fraction D g) : g = 0 := by
  have ha := Fraction.basic hc
  obtain ⟨b,hb,he⟩ := expansion hx ha hf hg
  unfold Balance at h
  rw [he] at h
  exact (mul_eq_zero.mp (highest hx hn ha (ha.moment hf) hb hg.high hf hg h)).elim
    id (high_zero hg)

omit [CharZero K] in
lemma Balance.expanded (h : Balance D c u) (hc : D c = 0) :
    u^2 * D (D (D u)) + (4*D u - 4*c - 2*u)*u*D (D u) +
      (D u-2*c)*(D u-c)^2 - 4*u*D u*D u + 6*c*u*D u - 2*c^2*u = 0 := by
  unfold Balance moment at h
  simp only [map_sub,map_add,d_sq,Derivation.leibniz,d_two,hc,smul_eq_mul] at h
  linear_combination h

end TranslationODE
end Heat.Flows
