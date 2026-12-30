module

public import Heat.Helmholtz.RayGate

@[expose] public section

/-! The Helmholtz equation leaves only derivatives with at most one occurrence of the third spatial coordinate. -/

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

def cart (f : Batch p) (i j k : ℕ) :=
  (d 0)^[i] ((d 1)^[j] ((d 2)^[k] f))

lemma comm (f : Batch p) (i j : Fin 3) (n : ℕ) :
    d i ((d j)^[n] f) = (d j)^[n] (d i f) :=
  (show Function.Commute (d (p:=p) i) (d j) from d_comm i j).iterate_right n f

lemma dx (f : Batch p) (i j k : ℕ) : d 0 (cart f i j k) = cart f (i+1) j k :=
  (Function.iterate_succ_apply' _ _ _).symm

lemma dy (f : Batch p) (i j k : ℕ) : d 1 (cart f i j k) = cart f i (j+1) k := by
  rw [cart,comm,cart,Function.iterate_succ_apply']

lemma dz (f : Batch p) (i j k : ℕ) : d 2 (cart f i j k) = cart f i j (k+1) := by
  rw [cart,comm,comm (i:=2) (j:=1),cart,Function.iterate_succ_apply']

lemma d_eigen {μ : Ω → ℝ} (h : lap f = const p μ*f) (i : Fin 3) (n : ℕ) :
    lap ((d i)^[n] f) = const p μ*((d i)^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply',lap_d,ih,d_mul,d_const,zero_mul,zero_add]

lemma cart_eigen {μ : Ω → ℝ} (h : lap f = const p μ*f) (i j k : ℕ) :
    lap (cart f i j k) = const p μ * cart f i j k :=
  d_eigen (d_eigen (d_eigen h 2 k) 1 j) 0 i

lemma cart_trace {μ : Ω → ℝ} (h : lap f = const p μ*f) (i j k : ℕ) :
    cart f i j (k+2) = const p μ * cart f i j k - cart f i (j+2) k - cart f (i+2) j k := by
  have he := cart_eigen h i j k
  rw [←trace,dx,dx,dy,dy,dz,dz] at he
  linear_combination he

end Ray

end Heat.Helmholtz.Rational
