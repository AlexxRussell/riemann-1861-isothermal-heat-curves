module

public import Heat.Helmholtz.DrivenUnique

@[expose] public section

/-! An implicit reciprocal stays inverse when evolved by its differentiated equation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Driven
open Null (germs)
open Line (evaluate)
open Ray (Univariate)
open Realize (Space Spec Horizontal Bounded)
variable {J I : Type} {P : J → Poly (J ⊕ I)} {l : Fin 3}
  {y : J → ℝ} {g : I → germs 0} {z : J → germs 0}

open Realize (ringAt)
variable {r t : germs 0}

lemma univariate_poly (hz : ∀ j, Univariate l (z j)) (q : Poly J) :
    Univariate l (applyAt z q) := by
  intro i hi
  change (ringAt 0).D i (applyAt z q) = 0
  induction q using MvPolynomial.induction_on with
  | C j => rw [applyAt_C,Space.constant]
  | add A B ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | mul_X A j ha =>
    rw [map_mul,applyAt_X,Space.mul,ha,show (ringAt 0).D i (z j) = 0 from hz j i hi,
      zero_mul,mul_zero,zero_add]

lemma linear_zero (hr : Univariate l r) (ht : Univariate l t)
    (h₀ : evaluate 0 r = 0) (hd : Line.grad r l = r*t) : r = 0 := by
  let P : Unit → Poly (Unit ⊕ Unit) := fun _ =>
    MvPolynomial.X (.inl ()) * MvPolynomial.X (.inr ())
  let z : Unit → germs 0 := fun _ => r
  let w : Unit → germs 0 := fun _ => 0
  let g : Unit → germs 0 := fun _ => t
  have hz : Solves P l 0 g z := by
    refine ⟨fun _ => h₀,fun _ => hr,fun _ => ?_⟩
    simp only [P,map_mul,applyAt_X]
    exact hd
  have hw : Solves P l 0 g w := by
    refine ⟨fun _ => map_zero _,fun _ _ _ => Line.diff_zero _,fun _ => ?_⟩
    simp only [P,w,map_mul,applyAt_X,Sum.elim_inl,zero_mul]
    exact Line.diff_zero _
  exact congrFun (hz.unique hw (fun _ => ht)) ()

lemma D_one (i : Fin 3) : (ringAt 0).D i 1 = 0 := by
  simpa using (ringAt 0).constant i 1

lemma inverse (hr : Univariate l r) (ht : Univariate l t)
    (h₀ : evaluate 0 r * evaluate 0 t = 1)
    (hd : (ringAt 0).D l t = -(t*t*(ringAt 0).D l r)) : r*t = 1 := by
  apply sub_eq_zero.mp
  apply linear_zero (l:=l) (t:=-(t*(ringAt 0).D l r))
  · intro i hi
    change (ringAt 0).D i _ = 0
    rw [map_sub,Space.mul,D_one,show (ringAt 0).D i r = 0 from hr i hi,
      show (ringAt 0).D i t = 0 from ht i hi]
    ring
  · intro i hi
    change (ringAt 0).D i _ = 0
    rw [map_neg,Space.mul,show (ringAt 0).D i t = 0 from ht i hi,
      show (ringAt 0).D i ((ringAt 0).D l r) = 0 from hr.next i hi]
    ring
  · rw [map_sub,map_mul,map_one,h₀,sub_self]
  change (ringAt 0).D l _ = _
  rw [map_sub,Space.mul,D_one,hd]
  ring

end Driven

end Heat.Helmholtz.Rational
