module

public import Heat.Flows.TranslationODEPrimitive
public import Heat.Flows.TranslationODEDegree

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

omit [CharZero K] in
lemma normalize (hp : D (D p) = 0) (h : D p ≠ 0) :
    D (p/D p) = 1 := by
  have hh := congrArg D (div_mul_cancel₀ p h)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,mul_zero,zero_add] at hh
  exact mul_left_cancel₀ h (hh.trans (mul_one _).symm)

/-- A single nontrivial affine relation from two independent heat
snapshots suffices to reduce the nonlinear ODE to affine profiles. -/
theorem Balance.affine (h : Balance D c u) (hc : D c = 0)
    (hx : D x = -(2*x)) (hn : x ≠ 0) (hp : D (D p) = 0) (hm : p ≠ 0)
    (ha : D (D a) = 0) (hb : D (D b) = 0)
    (he : p*D u + 2*D p*u = a+x*b) : D (D u) = 0 := by
  by_cases hz : D p = 0
  · rw [hz,mul_zero,zero_mul,add_zero] at he
    obtain ⟨f,g,hf,hg,hu,hd⟩ := split hx (linear_coeff ha) (linear_coeff hb)
      (u := p*u) (by rw [Derivation.leibniz,hz,smul_zero,add_zero,smul_eq_mul,he])
    have hh : u = f/p + x*(g/p) := by
      apply mul_left_cancel₀ hm
      rw [hu]; field_simp
    have hu' := h
    rw [hh] at hu'
    have hr := Fraction.basic hz
    have hl := hu'.pure hx hn hc ((Fraction.of_finite hf).div hr) ((Fraction.of_finite hg).div hr)
    rw [hl,mul_zero,add_zero] at hh
    apply quadratic h hc
    have hf' : p*u = f := by rw [hh]; field_simp
    have h₁ : D (D (D (p*u))) = 0 := by rw [hf',hd,ha]
    simp only [Derivation.leibniz,hz,mul_zero,add_zero,smul_eq_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hm
  let z := p/D p
  have h₁ : D z = 1 := normalize hp hz
  have hs := linear_coeff hp
  have hd : D (p^2*u) = p*a + x*(p*b) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq]
    linear_combination p*he
  obtain ⟨f,g,hf,hg,hu,hf'⟩ := split hx (hs.mul (linear_coeff ha)) (hs.mul (linear_coeff hb)) hd
  have hh : u = f/p^2 + x*(g/p^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [hu]; field_simp
  have hu' := h
  rw [hh] at hu'
  have hr := (Fraction.of_finite hs).sq
  have hl := hu'.pure hx hn hc ((Fraction.of_finite hf).div hr) ((Fraction.of_finite hg).div hr)
  rw [hl,mul_zero,add_zero] at hh
  have h₀ : p^2*u = f := by rw [hh]; field_simp
  apply successively h hc h₁
  have he' : z^2*u * (D p)^2 = f := by rw [← h₀]; unfold z; field_simp
  have hh' : D (D (D (D (z^2*u * (D p)^2)))) = 0 := by
    rw [he',hf']
    simp only [Derivation.leibniz,map_add,smul_eq_mul,hp,ha,mul_zero,add_zero,zero_add]
  have hD : D ((D p)^2) = 0 := by rw [d_sq,hp,mul_zero]
  have hl (y : K) : D (y*(D p)^2) = D y * (D p)^2 := by
    rw [Derivation.leibniz,hD,smul_zero,zero_add,smul_eq_mul,mul_comm]
  simp only [hl] at hh'
  exact (mul_eq_zero.mp hh').resolve_right (pow_ne_zero _ hz)

end TranslationODE
end Heat.Flows
