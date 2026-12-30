module

public import Heat.Flows.TranslationODEMoment

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

lemma highest (hx : D x = -(2*x)) (hn : x ≠ 0)
    (hc : Fraction D c) (ha : Fraction D a) (hb : Fraction D b) (hd : Fraction D d)
    (hf : Fraction D f) (hg : Fraction D g)
    (he : D ((f+x*g)*(a+b*x+d*x^2)) = 2*c*(a+b*x+d*x^2)) :
    g*d = 0 := by
  let A := f*a
  let B := f*b+g*a
  let C := f*d+g*b
  let J := g*d
  have hA : Fraction D A := hf.mul ha
  have hB : Fraction D B := (hf.mul hb).add (hg.mul ha)
  have hC : Fraction D C := (hf.mul hd).add (hg.mul hb)
  have hJ : Fraction D J := hg.mul hd
  have h₂ := Fraction.two D
  have h₄ : Fraction D 4 := Fraction.basic (d_four D)
  have h₆ : D 6 = 0 := by simpa using D.map_natCast 6
  have hₖ := Fraction.basic h₆
  have H := h₂.mul hc
  have hp : (f+x*g)*(a+b*x+d*x^2) = A+B*x+C*x^2+J*x^3 := by
    unfold A B C J
    ring
  rw [hp] at he
  have h₃ : D (x^3) = 3*x^2*D x := by
    rw [pow_succ,Derivation.leibniz,d_sq,smul_eq_mul,smul_eq_mul]; ring
  simp only [map_add,h₃,d_sq,Derivation.leibniz,smul_eq_mul,hx] at he
  have hh : D A-2*c*a + (D B-2*B-2*c*b)*x + (D C-4*C-2*c*d)*x^2 +
      (D J-6*J)*x^3 = 0 := by linear_combination he
  have ht := (powers3 hx hn (hA.derivative.sub (H.mul ha))
    ((hB.derivative.sub (h₂.mul hB)).sub (H.mul hb))
    ((hC.derivative.sub (h₄.mul hC)).sub (H.mul hd))
    (hJ.derivative.sub (hₖ.mul hJ)) hh).2.2.2
  exact hJ.eigen h₆ (by norm_num) (sub_eq_zero.mp ht)

end TranslationODE
end Heat.Flows
