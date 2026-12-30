module

public import Heat.Flows.TranslationODERemoval

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

lemma primitive (h : FiniteOrder D x) (hc : D c = 0) (hn : c ≠ 0) :
    ∃ g, FiniteOrder D g ∧ D g - c*g = x := by
  induction h with
  | zero => exact ⟨0,.zero,by simp⟩
  | @next x hx ih =>
    obtain ⟨g,hg,he⟩ := ih
    let b := c⁻¹
    have hb : b*c = 1 := inv_mul_cancel₀ hn
    have ht : D b = 0 := by
      have hh := congrArg D hb
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hc,mul_zero,zero_add,
        D.map_one_eq_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hn
    refine ⟨b*(g-x),(FiniteOrder.const ht).mul (by
      rw [sub_eq_add_neg]; exact hg.add (FiniteOrder.next hx).neg),?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,ht]
    linear_combination b*he + x*hb

lemma split (hx : D x = -(2*x)) (ha : FiniteOrder D a) (hb : FiniteOrder D b)
    (ht : D u = a + x*b) [CharZero K] :
    ∃ f g, FiniteOrder D f ∧ FiniteOrder D g ∧ u = f+x*g ∧ D f = a := by
  obtain ⟨g,hg,he⟩ := primitive hb (d_two D) (by norm_num)
  have hf : D (u-x*g) = a := by
    rw [map_sub,ht,Derivation.leibniz,hx,smul_eq_mul,smul_eq_mul]
    linear_combination -x*he
  refine ⟨u-x*g,g,.next ?_,hg,by ring,hf⟩
  rwa [hf]

lemma linear_coeff (ha : D (D a) = 0) : FiniteOrder D a := .next (.const ha)

end TranslationODE
end Heat.Flows
