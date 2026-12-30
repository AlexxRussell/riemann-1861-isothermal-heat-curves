module

public import Heat.Helmholtz.RayPolynomial

@[expose] public section

/-! Both kinds of differentiation on a polynomial family have controlled leading variations. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open ScalarJet (GA lift solid)
open Heat.Helmholtz.Invertible (Bin cd pd)
variable {Y Z T : ComplexBatch p}

open Polynomial
open Heat.Helmholtz.Invertible (column bend qcoord)
variable {P Q : ∀ y, Bin (p y)}


lemma Stable.derive (h : Stable s u x v n P) : Stable s u x v n (formal P) := by
  induction h with
  | scalar h =>
    convert Stable.zero (s:=s) (u:=u) (x:=x) (v:=v) (n:=n) using 1
    funext y
    simp [formal,embedC]
  | X =>
    convert Stable.one (s:=s) (u:=u) (x:=x) (v:=v) (n:=n) using 1
    funext y
    simp [formal,freeX]
  | add _ _ h k => convert h.add k using 1;funext y;simp [formal]
  | sub _ _ h k => convert h.sub k using 1;funext y;simp [formal]
  | mul ha hb h k =>
    convert (h.mul hb).add (ha.mul k) using 1
    funext y
    simp only [formal,Pi.mul_apply,Pi.add_apply,derivative_mul]

lemma Stable.grad (h : Stable s u x v (n+2) P) (i : Fin 3) :
    Stable s u x v (n+1) (spatial i P) := by
  induction h with
  | scalar h =>
    convert Stable.scalar (h.grad i) using 1
    funext y
    simp [spatial,embedC,Invertible.pd_C,partialC]
  | X =>
    convert Stable.zero (s:=s) (u:=u) (x:=x) (v:=v) (n:=n+1) using 1
    funext y
    simp [spatial,freeX,Invertible.pd_X]
  | add _ _ h k => convert h.add k using 1;funext y;simp [spatial]
  | sub _ _ h k => convert h.sub k using 1;funext y;simp [spatial]
  | mul ha hb h k =>
    convert (h.mul (hb.le (Nat.le_succ _))).add ((ha.le (Nat.le_succ _)).mul k) using 1
    funext y
    simp only [spatial,Pi.mul_apply,Pi.add_apply,Derivation.leibniz,smul_eq_mul]
    ring

lemma chain {o : Point} (X : Point) (P : Bin o) (z : GA o) :
    cd X (P.eval z) = (pd X P).eval z + P.derivative.eval z * cd X z := by
  induction P using Polynomial.induction_on with
  | C a => simp [Invertible.pd_C]
  | add P Q h k => simp only [eval_add,map_add,h,k];ring
  | monomial a n h =>
    rw [pow_succ,←mul_assoc]
    generalize C n * Polynomial.X ^ a = Q at h ⊢
    simp only [eval_mul,eval_X,Derivation.leibniz,derivative_mul,derivative_X,smul_eq_mul,
      Invertible.pd_X,eval_add,eval_zero,eval_one,h]
    ring

end Ray

end Heat.Helmholtz.Rational
