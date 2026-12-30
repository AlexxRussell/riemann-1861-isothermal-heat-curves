module

public import Heat.Helmholtz.VerticalDegree

@[expose] public section

/-! The product rule for the leading coefficients of vertical germs. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {N : Field3} {p : Point} {n m : ℕ} {a b : ℝ} {f g : Scalar}

lemma Basic.grade (h : Basic N p f) : Grade N p 0 f (f p) := .base h

namespace Grade

lemma mul_base (h : Grade N p n f a) (k : Grade N p 0 g b) :
    Grade N p n (f*g) (a*b) := by
  induction n generalizing f a with
  | zero => exact (h.basic.mul k.basic).grade.adjust (by simp [h.coeff,k.coeff])
  | succ n ih =>
    apply step (h.ana.mul k.ana)
    rw [← mul_assoc]
    refine (ih h.lower).congr ?_
    filter_upwards [adv_mul N h.ana k.ana,k.basic.flat] with x hx hg
    simp [hx,hg]

lemma mul (h : Grade N p n f a) (k : Grade N p m g b) :
    Grade N p (n+m) (f*g) (a*b) := by
  induction n generalizing f a m g b with
  | zero =>
    rw [Nat.zero_add,mul_comm f g,mul_comm a b]
    exact k.mul_base h
  | succ n ih =>
    induction m generalizing g b with
    | zero => exact h.mul_base k
    | succ m ih' =>
      apply step (h.ana.mul k.ana)
      have e₁ := ih h.lower k
      rw [show n+(m+1) = (n+1)+m by omega] at e₁
      exact ((e₁.add (ih' k.lower)).adjust (by
        change _ = (((n+1+m:ℕ):ℝ)+1)*(a*b)
        push_cast
        ring)).congr
        (adv_mul N h.ana k.ana).symm

lemma scale (h : Grade N p n f a) (r : ℝ) :
    Grade N p n ((fun _ => r)*f) (r*a) := by
  simpa only [Nat.zero_add] using! ((Basic.const N p r).grade.mul h)

lemma right_scale (h : Grade N p n f a) (r : ℝ) :
    Grade N p n (f*(fun _ => r)) (a*r) := h.mul_base (Basic.const N p r).grade

lemma sq (h : Grade N p n f a) : Grade N p (n+n) (f^2) (a^2) := by
  rw [pow_two,pow_two]
  exact h.mul h

end Grade

end Heat.Helmholtz.Fiber
