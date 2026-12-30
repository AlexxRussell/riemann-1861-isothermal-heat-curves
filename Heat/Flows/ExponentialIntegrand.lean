module

public import Heat.Flows.ExponentialLeading

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Proportion

open TranslationODE

variable {P : Model K} {X Y Z a b c d f g x y z : K}
def intercept (P : Model K) (a : K) := (P.δ a+1+a)/2
def slope (P : Model K) (b : K) := (P.δ b+3*b)/2

lemma d_three (D : Derivation ℤ K K) : D 3 = 0 := by simpa using D.map_natCast 3

lemma Short.intercept (ha : Short P X a) (hx : Line P X) (hn : X ≠ 0) :
    Fraction P.δ (Proportion.intercept P a) := by
  have hf := ha.rational hx hn
  exact ((hf.derivative.add (Fraction.one _)).add hf).div (Fraction.two _)

lemma Short.slope (ha : Short P X a) (hx : Line P X) (hn : X ≠ 0) :
    Fraction P.δ (Proportion.slope P a) := by
  have hf := ha.rational hx hn
  exact (hf.derivative.add ((Fraction.basic (d_three _)).mul hf)).div (Fraction.two _)

namespace Equations
variable (h : Equations P)
include h

lemma D_intercept (ha : Short P X a) (hx : Line P X) (hn : X ≠ 0) :
    Fraction P.δ (P.D (intercept P a)) := by
  rw [intercept,Moving.half,map_add,map_add,Derivation.map_one_eq_zero,add_zero]
  exact ((h.Dx ha hx hn).add (h.horizontal ha hx hn)).div (Fraction.two _)

lemma D_slope (ha : Short P X a) (hx : Line P X) (hn : X ≠ 0) :
    Fraction P.δ (P.D (slope P a)) := by
  rw [slope,Moving.half,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_three,
    mul_zero,add_zero]
  exact ((h.Dx ha hx hn).add ((Fraction.basic (d_three _)).mul
    (h.horizontal ha hx hn))).div (Fraction.two _)

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
