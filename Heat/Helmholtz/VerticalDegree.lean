module

public import Heat.Helmholtz.BasicScalar

@[expose] public section

/-! A bound on polynomial degree along the integral curves of N.
Grade N p n f a means the (n+1)-st vertical derivative vanishes as a
germ and the n-th equals n! a at p. No convergent series is needed. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


inductive Grade (N : Field3) (p : Point) : ℕ → Scalar → ℝ → Prop
  | base {f : Scalar} (h : Basic N p f) : Grade N p 0 f (f p)
  | step {n : ℕ} {f : Scalar} {a : ℝ} (h : AnalyticAt ℝ f p)
      (next : Grade N p n (adv N f) ((n+1 : ℝ)*a)) : Grade N p (n+1) f a

variable {N X : Field3} {p : Point} {f g : Scalar} {n m : ℕ} {a b : ℝ}

namespace Grade

lemma ana (h : Grade N p n f a) : AnalyticAt ℝ f p := by
  cases h with
  | base hf => exact hf.ana
  | step hf _ => exact hf

lemma basic (h : Grade N p 0 f a) : Basic N p f := by
  cases h with | base hf => exact hf

lemma coeff (h : Grade N p 0 f a) : f p = a := by cases h; rfl

lemma lower (h : Grade N p (n+1) f a) : Grade N p n (adv N f) ((n+1 : ℝ)*a) := by
  cases h with | step _ h' => exact h'

lemma adjust (h : Grade N p n f a) (e : a = b) : Grade N p n f b := e ▸ h

lemma congr (h : Grade N p n f a) (he : f =ᶠ[𝓝 p] g) : Grade N p n g a := by
  induction n generalizing f g a with
  | zero => exact (base (h.basic.congr he)).adjust (he.eq_of_nhds.symm.trans h.coeff)
  | succ n ih => exact step (h.ana.congr he) (ih h.lower (adv_congr N he))

lemma zero (N : Field3) (p : Point) (n : ℕ) : Grade N p n 0 0 := by
  induction n with
  | zero => exact base (Basic.const N p 0)
  | succ n ih =>
    apply step (show AnalyticAt ℝ (0 : Scalar) p from analyticAt_const)
    rw [mul_zero]
    exact ih.congr (Eventually.of_forall fun x => (D_const (N x) x (0:ℝ)).symm)

lemma unique (h : Grade N p n f a) (k : Grade N p n f b) : a = b := by
  induction n generalizing f a b with
  | zero => exact h.coeff.symm.trans k.coeff
  | succ n ih => exact mul_left_cancel₀ (by positivity : (n+1:ℝ) ≠ 0) (ih h.lower k.lower)

lemma vanish (h : Grade N p n f a) (he : f =ᶠ[𝓝 p] 0) : a = 0 :=
  (h.congr he).unique (zero _ _ _)

lemma raise (h : Grade N p n f a) : Grade N p (n+1) f 0 := by
  induction n generalizing f a with
  | zero =>
    apply step h.ana
    rw [mul_zero]
    exact (zero _ _ _).congr h.basic.flat.symm
  | succ n ih =>
    apply step h.ana
    rw [mul_zero]
    exact ih h.lower

lemma pad (h : Grade N p n f a) (hm : n < m) : Grade N p m f 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : m = n
    · subst m; exact h.raise
    exact (ih (by omega)).raise

lemma add (h : Grade N p n f a) (k : Grade N p n g b) : Grade N p n (f+g) (a+b) := by
  induction n generalizing f g a b with
  | zero => exact (base (h.basic.add k.basic)).adjust (by simp [h.coeff,k.coeff])
  | succ n ih =>
    apply step (h.ana.add k.ana)
    rw [mul_add]
    exact (ih h.lower k.lower).congr (adv_add N h.ana k.ana).symm

lemma sub (h : Grade N p n f a) (k : Grade N p n g b) : Grade N p n (f-g) (a-b) := by
  induction n generalizing f g a b with
  | zero => exact (base (h.basic.sub k.basic)).adjust (by simp [h.coeff,k.coeff])
  | succ n ih =>
    apply step (h.ana.sub k.ana)
    rw [mul_sub]
    exact (ih h.lower k.lower).congr (adv_sub N h.ana k.ana).symm

end Grade

end Heat.Helmholtz.Fiber
