module

public import Heat.Helmholtz.RayCartesian

@[expose] public section

/-! A square array of size (n+1)² stores the free initial derivatives of one Helmholtz eigenmode. -/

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

abbrev Coordinate (n : ℕ) := Fin 3 ⊕ Fin 3 × Fin (n+1) × Fin (n+1)

lemma coordinate_card (n : ℕ) : Fintype.card (Coordinate n) = 3 + 3*(n+1)^2 := by
  simp only [Coordinate,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pow_two]

def grid (f : Batch p) (n : ℕ) (i j : Fin (n+1)) :=
  if i.val+j.val ≤ n then cart f i j 0 else cart f (n-i.val) (n-j.val) 1

def state (D : Source p) (n : ℕ) : Coordinate n → Batch p
  | .inl i => const p (D.rates i)
  | .inr (a,i,j) => grid (D.modes a) n i j

lemma visible_grid (D : Source p) (n : ℕ) (a : Fin 3) (i j : ℕ) (hi : i+j ≤ n) :
    Known (readAt p) (state D n) (cart (D.modes a) i j 0) := by
  have h := Known.coord (s:=state D n) (τ:=readAt p)
    (.inr (a,⟨i,by omega⟩,⟨j,by omega⟩))
  rw [state,grid,ite_eq_left hi] at h
  exact h

lemma visible_upper (D : Source p) (n : ℕ) (a : Fin 3) (i j : ℕ) (hi : i+j+1 ≤ n) :
    Known (readAt p) (state D n) (cart (D.modes a) i j 1) := by
  have h := Known.coord (s:=state D n) (τ:=readAt p)
    (.inr (a,⟨n-i,by omega⟩,⟨n-j,by omega⟩))
  simp only [state,grid,show ¬(n-i+(n-j) ≤ n) by omega,ite_false,
    show n-(n-i)=i by omega,show n-(n-j)=j by omega] at h
  exact h

lemma visible_rate (D : Source p) (n : ℕ) (i : Fin 3) :
    Known (readAt p) (state D n) (const p (D.rates i)) :=
  Known.coord (s:=state D n) (.inl i)

lemma visible_cart (D : Source p) (n : ℕ) (a : Fin 3) (i j k : ℕ) (hi : i+j+k ≤ n) :
    Known (readAt p) (state D n) (cart (D.modes a) i j k) := by
  induction k using Nat.strong_induction_on generalizing i j with
  | ind k ih =>
    match k with
    | 0 => exact visible_grid D n a i j hi
    | 1 => exact visible_upper D n a i j hi
    | k+2 =>
      rw [cart_trace (D.eigen a)]
      exact (((visible_rate D n a).mul (ih k (by omega) i j (by omega))).sub
        (ih k (by omega) i (j+2) (by omega))).sub (ih k (by omega) (i+2) j (by omega))

end Ray

end Heat.Helmholtz.Rational
