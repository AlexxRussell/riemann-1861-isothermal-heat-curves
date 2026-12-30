module

public import Heat.Flows.TranslationODEBalance

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

/-- The constant term through order three, even when the
coefficients lie in a nontrivial field of constants. -/
lemma taylor (hp : D p = 1) (hx : D (D (D (D x))) = 0) :
    ∃ a b c d, D a = 0 ∧ D b = 0 ∧ D c = 0 ∧ D d = 0 ∧
      x = a + p*(b + p*(c+p*d)) := by
  let d := D (D (D x))/6
  let c := D (D x)/2-3*p*d
  let b := D x-2*p*c-3*p^2*d
  let a := x-p*(b+p*(c+p*d))
  have hd : D d = 0 := by
    have hh : D (6:K) = 0 := by simpa using D.map_natCast 6
    have he := congrArg D (show 6*d = D (D (D x)) by unfold d; ring)
    rw [Derivation.leibniz,smul_eq_mul,hh,smul_zero,add_zero,hx] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have h₃ : D (3:K) = 0 := by simpa using D.map_natCast 3
  have hc : D c = 0 := by
    have he := congrArg D (show 2*c = D (D x)-6*p*d by unfold c; ring)
    simp only [Derivation.leibniz,map_sub,smul_eq_mul,hp,hd,d_two,
      show D (6:K) = 0 by simpa using D.map_natCast 6] at he
    have hh : 6*d = D (D (D x)) := by unfold d; ring
    linear_combination (he - hh)/2
  have hb : D b = 0 := by
    unfold b
    simp only [map_sub,d_sq,hp,Derivation.leibniz,smul_eq_mul,hd,hc,h₃,d_two]
    unfold c
    ring
  have ha : D a = 0 := by
    unfold a
    simp only [map_sub,map_add,hp,Derivation.leibniz,smul_eq_mul,hd,hc,hb]
    unfold b
    ring
  exact ⟨a,b,c,d,ha,hb,hc,hd,by unfold a; ring⟩

omit [CharZero K] in
lemma reg_derivative (h : Reg D p x a) (hp : D p = 1) :
    ∃ b, Reg D p (D x) b := by
  induction h with
  | basic h => rw [h]; exact ⟨_,.zero _ _⟩
  | param => rw [hp]; exact ⟨_,.one _ _⟩
  | add _ _ i j =>
    obtain ⟨_,hi⟩ := i
    obtain ⟨_,hj⟩ := j
    rw [map_add]
    exact ⟨_,hi.add hj⟩
  | mul h k i j =>
    obtain ⟨_,hi⟩ := i
    obtain ⟨_,hj⟩ := j
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ⟨_,(h.mul hj).add (k.mul hi)⟩
  | neg _ i =>
    obtain ⟨_,hi⟩ := i
    rw [map_neg]
    exact ⟨_,hi.neg⟩

end TranslationODE
end Heat.Flows
