module

public import Heat.Helmholtz.RayCramer

@[expose] public section

/-! Graph contact makes both slope fields stationary at the leading order, including multiple-root charts. -/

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

variable {D : Source p} {w : Slot n → ℝ}

open Heat.Helmholtz.Invertible (Valid)
variable {S : ∀ x, Invertible.Sheet (readVec D.modes x)}


def slope (S : ∀ x, Invertible.Sheet (readVec D.modes x)) : Batch p := fun x => (S x).m

def incline (S : ∀ x, Invertible.Sheet (readVec D.modes x)) : Batch p := fun x => (S x).l

def tangent (D : Source p) := vector (D.modes 0) ⨯₃ vector (D.modes 1)

lemma normal_unit (S : ∀ x, Invertible.Sheet (readVec D.modes x)) :
    Good (readAt p) (tangent D ⬝ᵥ tangent D) := by
  intro y hy
  apply (S y).regular
  have ht := congrArg (fun r : ℝ => (r : ℂ)) hy
  change ((Line.evaluate (p y) ((tangent D ⬝ᵥ tangent D) y) : ℝ) : ℂ) = _ at ht
  simpa only [Invertible.axisC,Invertible.vec,Conic.tangent,tangent,vector,d,readVec,
    Function.comp_apply,dotProduct,Finset.sum_apply,cross_apply,Pi.mul_apply,Pi.sub_apply,
    Matrix.cons_val,Fin.sum_univ_three,map_add,map_sub,map_mul,Line.ev,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_zero] using ht

lemma vector_sense (hn : 1 ≤ n) (h : Seen s n D) (hv : Probe (readAt p) s (unknown D n) x w)
    (i j : Fin 3) :
    Sense s (unknown D n) x w n (vector (D.modes i) j) (Line.grad (bump (p x) n w i) j) :=
  (graded_packet hn h hv 0 i).now.grad j

lemma graph_contact (hn : 12 ≤ n) (h : Seen s n D)
    (hv : Probe (readAt p) s (unknown D n) x w) (hs : Valid (S x)) (i : Fin 3) :
    Sense s (unknown D n) x w n (vector (D.modes 2) i)
      ((slope S x • Line.grad (bump (p x) n w 0) +
         incline S x • Line.grad (bump (p x) n w 1)) i) := by
  apply (vector_sense (by omega) h hv 2 i).change
  have he := Line.lower (hs.contact hn (layer (by omega) h hv)
    (conditions (by omega) h hv)) (axis i)
  have hi := (vanish (p x) n).add_mem he ((vanish _ _).add_mem
    ((vanish _ _).mul_mem_left (diff (axis i) (S x).m) (vanishing h hv 0))
    ((vanish _ _).mul_mem_left (diff (axis i) (S x).l) (vanishing h hv 1)))
  convert hi using 1
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Line.grad,Null.diff_sub,diff_add,
    diff_mul,slope,incline]
  ring

lemma stationary (hn : 12 ≤ n) (h : Seen s n D)
    (hv : Probe (readAt p) s (unknown D n) x w) (hs : Valid (S x)) :
    Steady s (unknown D n) x w n (slope S) ∧
    Steady s (unknown D n) x w n (incline S) := by
  cases n with
  | zero => omega
  | succ n =>
    have he : vector (D.modes 2) = slope S • vector (D.modes 0) + incline S • vector (D.modes 1) :=
      funext fun i => funext fun y => congrFun (S y).graph i
    have h₁ := vector_sense (by omega) h hv
    have h₂ := graph_contact hn h hv hs
    constructor
    · exact eliminate (h₁ 0) (h₁ 1) h₂ (normal_unit S) he rfl
    apply eliminate (h₁ 1) (h₁ 0) h₂ _ (he.trans (add_comm _ _)) (add_comm _ _)
    rw [←cross_anticomm (vector (D.modes 0)),neg_dotProduct,dotProduct_neg,neg_neg]
    exact normal_unit S

end Ray

end Heat.Helmholtz.Rational
