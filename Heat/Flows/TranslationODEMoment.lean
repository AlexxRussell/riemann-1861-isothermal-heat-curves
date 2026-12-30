module

public import Heat.Flows.TranslationODEPowers

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

/-- The rescaled tangential Laplacian after making log speed
the transverse coordinate. -/
def moment (D : Derivation ℤ K K) (c u : K) :=
  u * D (D u) + (D u-c)^2 - u*(2*D u-c)

def Balance (D : Derivation ℤ K K) (c u : K) :=
  D (u * moment D c u) = 2*c*moment D c u

def high (D : Derivation ℤ K K) (g : K) :=
  g * D (D g) + (D g)^2 - 10*g*D g + 12*g^2

lemma Fraction.moment (hc : Fraction D c) (hf : Fraction D f) :
    Fraction D (TranslationODE.moment D c f) :=
  ((hf.mul hf.derivative.derivative).add (hf.derivative.sub hc).sq).sub
    (hf.mul (((two _).mul hf.derivative).sub hc))

lemma Fraction.high (hg : Fraction D g) : Fraction D (TranslationODE.high D g) := by
  have ha : Fraction D 10 := basic (by simpa using D.map_natCast 10)
  have hb : Fraction D 12 := basic (by simpa using D.map_natCast 12)
  exact (((hg.mul hg.derivative.derivative).add hg.derivative.sq).sub
    ((ha.mul hg).mul hg.derivative)).add (hb.mul hg.sq)

lemma high_zero [CharZero K] (hg : Fraction D g) (he : high D g = 0) : g = 0 := by
  have h₁ : D (D (g^2)-4*g^2) = 6*(D (g^2)-4*g^2) := by
    simp only [map_sub,d_sq,Derivation.leibniz,d_four,d_two,smul_eq_mul]
    unfold high at he
    linear_combination 2*he
  have h₄ : Fraction D 4 := Fraction.basic (d_four D)
  have h₂ := (hg.sq.derivative.sub (h₄.mul hg.sq)).eigen
    (show D 6 = 0 by simpa using D.map_natCast 6) (by norm_num) h₁
  by_contra hx
  exact pow_ne_zero 2 hx (hg.sq.eigen (d_four D) (by norm_num) (sub_eq_zero.mp h₂))

lemma expansion (hx : D x = -(2*x)) (hc : Fraction D c)
    (hf : Fraction D f) (hg : Fraction D g) :
    ∃ b, Fraction D b ∧
      moment D c (f+x*g) = moment D c f + b*x + high D g*x^2 := by
  let t := D g-2*g
  let z := D (D g)-4*D g+4*g
  have ht : Fraction D t := hg.derivative.sub ((Fraction.two _).mul hg)
  have h₄ : Fraction D 4 := Fraction.basic (d_four D)
  have hz : Fraction D z := (hg.derivative.derivative.sub (h₄.mul hg.derivative)).add (h₄.mul hg)
  refine ⟨f*z + g*D (D f) + 2*(D f-c)*t - g*(2*D f-c) - 2*f*t,?_,?_⟩
  · have h₂ := Fraction.two D
    exact ((((hf.mul hz).add (hg.mul hf.derivative.derivative)).add
      ((h₂.mul (hf.derivative.sub hc)).mul ht)).sub (hg.mul
        ((h₂.mul hf.derivative).sub hc))).sub ((h₂.mul hf).mul ht)
  unfold moment high z t
  simp only [map_add,map_neg,Derivation.leibniz,hx,d_two,smul_eq_mul]
  ring

end TranslationODE
end Heat.Flows
