module

public import Heat.Helmholtz.StiffState

@[expose] public section

/-! The Cartesian table is equivalent to coordinate derivatives through spatial order four. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}


lemma cartesian {i : ℕ} (h : Jet s (i+j+k+n) f) : Jet s n (cart f i j k) := by
  induction i generalizing j k n with
  | succ i ih =>
    rw [←Ray.dx]
    have hh := ih (n:=n+1) (j:=j) (k:=k) (h.le (by omega))
    exact hh.lower _
  | zero =>
    induction j generalizing k n with
    | succ j ih =>
      rw [←Ray.dy]
      have hh := ih (n:=n+1) (k:=k) (h.le (by omega))
      exact hh.lower _
    | zero =>
      induction k generalizing n with
      | zero => exact h.le (by omega)
      | succ k ih =>
        rw [←Ray.dz]
        exact (ih (n:=n+1) (h.le (by omega))).lower _

lemma indexed (D : Bundle p) (z : ComplexBatch p) (i j k : ℕ)
    (hn : i+j+k+n ≤ 4) : Jet (state D z) n (cart D.r i j k) := by
  induction n generalizing i j k with
  | zero => exact Known.coord (s:=state D z) (spatial (idx i j k hn))
  | succ n ih =>
    apply Jet.up (f:=cart D.r i j k) (Known.coord (s:=state D z) (spatial (idx i j k (by omega))))
    intro a
    fin_cases a
    · change Jet (state D z) n (d 0 (cart D.r i j k))
      rw [Ray.dx];exact ih _ _ _ (by omega)
    · change Jet (state D z) n (d 1 (cart D.r i j k))
      rw [Ray.dy];exact ih _ _ _ (by omega)
    change Jet (state D z) n (d 2 (cart D.r i j k))
    rw [Ray.dz];exact ih _ _ _ (by omega)

lemma label (D : Bundle p) (z : ComplexBatch p) : Jet (state D z) 4 D.r :=
  indexed D z 0 0 0 (by decide)

end Stiff

end Heat.Helmholtz.Rational
