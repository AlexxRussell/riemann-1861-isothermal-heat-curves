module

public import Heat.Helmholtz.RayPrefix

@[expose] public section

/-! The square array both recovers and is recovered from spatial jets of the indicated order. -/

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

lemma visible_jet (D : Source p) (n : ℕ) (a : Fin 3) (i j k r : ℕ) (hi : i+j+k+r ≤ n) :
    Jet (state D n) r (cart (D.modes a) i j k) := by
  induction r generalizing i j k with
  | zero => exact visible_cart D n a i j k hi
  | succ r ih =>
    refine ⟨visible_cart D n a i j k (by omega),fun l => ?_⟩
    fin_cases l
    · change Jet _ _ (d 0 _)
      rw [dx]
      exact ih _ _ _ (by omega)
    · change Jet _ _ (d 1 _)
      rw [dy]
      exact ih _ _ _ (by omega)
    change Jet _ _ (d 2 _)
    rw [dz]
    exact ih _ _ _ (by omega)

lemma seen (D : Source p) (n : ℕ) : Seen (state D n) n D :=
  fun i => ⟨visible_jet D n i 0 0 0 n (by omega),visible_rate D n i⟩

lemma cart_known (h : Jet s n f) (i j k r : ℕ) (hi : i+j+k+r ≤ n) :
    Jet s r (cart f i j k) := by
  induction i generalizing r with
  | succ i ih =>
    rw [←dx]
    exact (ih (r+1) (by omega)).lower _
  | zero =>
    induction j generalizing r with
    | succ j ih =>
      rw [←dy]
      exact (ih (r+1) (by omega)).lower _
    | zero =>
      induction k generalizing r with
      | succ k ih =>
        rw [←dz]
        exact (ih (r+1) (by omega)).lower _
      | zero => exact h.le (by omega)

lemma state_known (h : Seen s (n+m) D) (j : Coordinate n) : Jet s m (state D n j) := by
  rcases j with i|⟨a,i,j⟩
  · exact Jet.fixed (h i).2 (d_const _ _) _
  rw [state,grid]
  split <;> exact cart_known (h a).1 _ _ _ m (by omega)

theorem complete (D : Source p) (hd : ∀ x, Conic.Decisive (readVec D.modes x)) :
    ∀ j, Jet (state D 12) 1 (state D 12 j) :=
  state_known (decisive (by decide) (seen D 12) hd)

end Ray

end Heat.Helmholtz.Rational
