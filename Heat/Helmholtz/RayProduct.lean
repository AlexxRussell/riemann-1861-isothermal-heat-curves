module

public import Heat.Helmholtz.RaySense

@[expose] public section

/-! Leibniz rule for the affine linear probe. A positive order prevents products of two unknowns. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

lemma Sense.mul (h : Sense s u x v (n+1) f F) (k : Sense s u x v (n+1) g G) :
    Sense s u x v (n+1) (f*g) (F*g x + f x*G) := by
  induction n generalizing f g F G with
  | zero =>
    refine ⟨h.low.mul k.low,by rw [map_add,map_mul,map_mul,h.ev,k.ev];ring,fun i => ?_⟩
    have hf : Lead (readAt p) s u x v (d i f) (evaluate _ (Line.grad F i)) := h.grad i
    have hg : Lead (readAt p) s u x v (d i g) (evaluate _ (Line.grad G i)) := k.grad i
    rw [d_mul,Sense,Line.grad,Null.diff_add,Null.diff_mul,Null.diff_mul]
    simp only [map_add,map_mul,h.ev,k.ev,zero_mul,mul_zero,add_zero,zero_add]
    exact (hf.right k.low).add (hg.left h.low)
  | succ n ih =>
    refine ⟨h.low.mul k.low,by rw [map_add,map_mul,map_mul,h.ev,k.ev];ring,fun i => ?_⟩
    rw [d_mul]
    convert (ih (h.grad i) k.down).add (ih h.down (k.grad i)) using 1
    simp only [Line.grad,d,Null.diff_add,Null.diff_mul]
    ring

lemma Sense.sum {K : Type*} [Fintype K] {f : K → Batch p} {F : K → germs (p x)}
    (h : ∀ i, Sense s u x v n (f i) (F i)) : Sense s u x v n (∑ i,f i) (∑ i,F i) := by
  classical
  generalize (Finset.univ : Finset K) = T
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact Sense.zero
  | @insert i T hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h i).add ih

lemma silent (h : Jet s n f) : Sense s u x v n f 0 := by
  induction n generalizing f with
  | zero => rw [Sense,map_zero];exact h.base.lead
  | succ n ih =>
    exact ⟨h.base,map_zero _,fun i => by rw [Line.grad,Line.diff_zero];exact ih (h.lower i)⟩

lemma Sense.fixed (h : Sense s u x v n f F) (hg : Jet s n g) :
    Sense s u x v n (f*g) (F*g x) := by
  cases n with
  | zero =>
    rw [Sense,map_mul]
    exact Lead.right h hg.base
  | succ n => simpa only [mul_zero,add_zero] using h.mul (silent hg)

end Ray

end Heat.Helmholtz.Rational
