module

public import Heat.Flows.TranslationODECoefficients

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}


lemma powers1 (hx : D x = -(2*x)) (hn : x ≠ 0)
    (ha : Fraction D a) (hb : Fraction D b)
    (he : a + b*x = 0) : a = 0 ∧ b = 0 := by
  by_cases hk : b = 0
  · simp only [hk,zero_mul,add_zero] at he
    exact ⟨he,hk⟩
  have hp := congrArg D he
  simp only [map_add,Derivation.leibniz,smul_eq_mul,hx,map_zero] at hp
  have hh : (b*D a-a*D b+2*(a*b)) = 0 := by
    linear_combination b*hp + (2*b-D b)*he
  have za := hh
  have va := ha.separate hb hk (show D 2 = 0 by simpa using D.map_natCast 2) (by norm_num) za
  simp only [va,zero_add] at he
  exact (hk ((mul_eq_zero.mp he).resolve_right hn)).elim

lemma powers2 (hx : D x = -(2*x)) (hn : x ≠ 0)
    (ha : Fraction D a) (hb : Fraction D b) (hc : Fraction D c)
    (he : a + b*x + c*x^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases hk : c = 0
  · simp only [hk,zero_mul,add_zero] at he
    obtain ⟨za,zb⟩ := powers1 hx hn ha hb he
    exact ⟨za,zb,hk⟩
  have hp := congrArg D he
  simp only [map_add,d_sq,Derivation.leibniz,smul_eq_mul,hx,map_zero] at hp
  have hh : (c*D a-a*D c+4*(a*c)) +
      (c*D b-b*D c+2*(b*c))*x = 0 := by
    linear_combination c*hp + (4*c-D c)*he
  obtain ⟨za,zb⟩ := powers1 hx hn
    (((hc.mul ha.derivative).sub (ha.mul hc.derivative)).add
      ((Fraction.basic (show D 4 = 0 by simpa using D.map_natCast 4)).mul (ha.mul hc)))
    (((hc.mul hb.derivative).sub (hb.mul hc.derivative)).add
      ((Fraction.basic (show D 2 = 0 by simpa using D.map_natCast 2)).mul (hb.mul hc))) hh
  have va := ha.separate hc hk (show D 4 = 0 by simpa using D.map_natCast 4) (by norm_num) za
  have vb := hb.separate hc hk (show D 2 = 0 by simpa using D.map_natCast 2) (by norm_num) zb
  simp only [va,vb,zero_mul,zero_add] at he
  exact (hk ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hn))).elim

lemma powers3 (hx : D x = -(2*x)) (hn : x ≠ 0)
    (ha : Fraction D a) (hb : Fraction D b) (hc : Fraction D c) (hd : Fraction D d)
    (he : a + b*x + c*x^2 + d*x^3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases hk : d = 0
  · simp only [hk,zero_mul,add_zero] at he
    obtain ⟨za,zb,zc⟩ := powers2 hx hn ha hb hc he
    exact ⟨za,zb,zc,hk⟩
  have hp := congrArg D he
  simp only [map_add,show D (x^3) = 3*x^2*D x by rw [pow_succ,Derivation.leibniz,d_sq,smul_eq_mul,smul_eq_mul]; ring,d_sq,Derivation.leibniz,smul_eq_mul,hx,map_zero] at hp
  have hh : (d*D a-a*D d+6*(a*d)) +
      (d*D b-b*D d+4*(b*d))*x +
      (d*D c-c*D d+2*(c*d))*x^2 = 0 := by
    linear_combination d*hp + (6*d-D d)*he
  obtain ⟨za,zb,zc⟩ := powers2 hx hn
    (((hd.mul ha.derivative).sub (ha.mul hd.derivative)).add
      ((Fraction.basic (show D 6 = 0 by simpa using D.map_natCast 6)).mul (ha.mul hd)))
    (((hd.mul hb.derivative).sub (hb.mul hd.derivative)).add
      ((Fraction.basic (show D 4 = 0 by simpa using D.map_natCast 4)).mul (hb.mul hd)))
    (((hd.mul hc.derivative).sub (hc.mul hd.derivative)).add
      ((Fraction.basic (show D 2 = 0 by simpa using D.map_natCast 2)).mul (hc.mul hd))) hh
  have va := ha.separate hd hk (show D 6 = 0 by simpa using D.map_natCast 6) (by norm_num) za
  have vb := hb.separate hd hk (show D 4 = 0 by simpa using D.map_natCast 4) (by norm_num) zb
  have vc := hc.separate hd hk (show D 2 = 0 by simpa using D.map_natCast 2) (by norm_num) zc
  simp only [va,vb,vc,zero_mul,zero_add] at he
  exact (hk ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hn))).elim

end TranslationODE
end Heat.Flows
