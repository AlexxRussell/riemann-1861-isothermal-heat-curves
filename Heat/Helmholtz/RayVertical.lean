module

public import Heat.Helmholtz.RayGraph

@[expose] public section

/-! Leading variations of vertical derivatives of spatial expressions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Null (diff diff_add diff_mul)
open scoped Line
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

variable {A B : Fin 3 → Batch p} {U V : Fin 3 → germs (p x)}


structure Vertical (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (A : Fin 3 → Batch p) (n : ℕ) (f : Batch p) (F : germs (p x)) : Prop where
  fixed : Steady s u x v n f
  move : Sense s u x v n (walk A f) F

lemma Vertical.add (h : Vertical s u x v A n f F) (k : Vertical s u x v A n g G) :
    Vertical s u x v A n (f+g) (F+G) := by
  refine ⟨h.fixed.add k.fixed,?_⟩
  rw [walk_add]
  exact h.move.add k.move

lemma Vertical.sub (h : Vertical s u x v A n f F) (k : Vertical s u x v A n g G) :
    Vertical s u x v A n (f-g) (F-G) := by
  refine ⟨h.fixed.sub k.fixed,?_⟩
  rw [walk_sub]
  exact h.move.sub k.move

lemma Vertical.mul (h : Vertical s u x v A (n+1) f F) (k : Vertical s u x v A (n+1) g G) :
    Vertical s u x v A (n+1) (f*g) (F*g x + f x*G) := by
  refine ⟨h.fixed.mul k.fixed,?_⟩
  rw [walk_mul]
  simpa only [zero_mul,mul_zero,zero_add,add_zero] using
    (h.move.mul k.fixed).add (Sense.mul h.fixed k.move)

lemma Vertical.up (ha : ∀ i, Jet s (n+1) (A i)) (h : Steady s u x v (n+2) f) :
    Vertical s u x v A (n+1) f 0 := by
  refine ⟨h.down,?_⟩
  have h₁ (i) : Steady s u x v (n+1) (A i * vector f i) :=
    (Steady.of_jet (ha i)).mul (h.grad i)
  have he : Sense s u x v (n+1) (∑ i, A i * vector f i) (∑ _ : Fin 3, 0) :=
    Sense.sum (F:=fun _ : Fin 3 => 0) h₁
  rw [Finset.sum_const_zero] at he
  exact he

lemma Vertical.silent (h : Vertical s u x v A n f F)
    (hv : Probe (readAt p) s u x v) (hz : f = 0) : F ∈ vanish (p x) n := by
  apply h.move.base hv
  rw [hz]
  simp only [walk,vector,dotProduct,d_zero,mul_zero,Finset.sum_const_zero]
  exact Jet.zero

end Ray

end Heat.Helmholtz.Rational
