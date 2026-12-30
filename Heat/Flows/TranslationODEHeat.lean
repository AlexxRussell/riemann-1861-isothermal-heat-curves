module

public import Heat.Flows.TranslationODEDichotomy

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

variable {R : Derivation ℤ K K} {j r s n : K}

/-- Coefficients in the Laplacian in the translation coordinate and
log speed coordinate. The second derivative in log speed vanishes
on a snapshot and on all of its Laplacian iterates. -/
def evolve (D R : Derivation ℤ K K) (j c u w f : K) :=
  R (R f) + j*(R (R f) + (D u-c)*R f + 2*u*D (R f) + w*D f)

structure Row (D R : Derivation ℤ K K) (j c u w f : K) : Prop where
  affine : D (D f) = 0
  first : D (D (R f)) = 0
  second : D (D (R (R f))) = 0
  stable : D (D (evolve D R j c u w f)) = 0

lemma affine_mul (ha : D (D a) = 0) (hb : D b = 0) : D (D (a*b)) = 0 := by
  simp only [Derivation.leibniz,smul_eq_mul,hb,mul_zero,zero_add,ha,add_zero]

lemma affine_sub (ha : D (D a) = 0) (hb : D (D b) = 0) : D (D (a-b)) = 0 := by
  rw [map_sub,map_sub,ha,hb,sub_zero]

lemma reciprocal (hj : D j = 2*j) (hn : j ≠ 0) : D j⁻¹ = -(2*j⁻¹) := by
  have hm := congrArg D (mul_inv_cancel₀ hn)
  rw [Derivation.leibniz,hj,smul_eq_mul,smul_eq_mul,D.map_one_eq_zero] at hm
  apply mul_left_cancel₀ hn
  linear_combination hm

lemma pair_equation (hf : Row D R j c u w f) (hg : Row D R j c u w g)
    (p₀ : p = R f*D g - R g*D f) (a₀ : a = R (R f)*D g - R (R g)*D f)
    (b₀ : b = evolve D R j c u w f*D g - evolve D R j c u w g*D f)
    (hj : j ≠ 0) :
    p*D u + 2*D p*u = c*p-a+j⁻¹*(b-a) := by
  apply mul_left_cancel₀ hj
  rw [mul_add j _ (j⁻¹*_ ),← mul_assoc j j⁻¹,mul_inv_cancel₀ hj,one_mul,p₀,a₀,b₀]
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,hf.affine,hg.affine,evolve]
  ring

end TranslationODE
end Heat.Flows
