module

public import Heat.Helmholtz.ConicTurn

@[expose] public section

/-! Transport of the seven bounded row tests under a change of affine chart. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {n m d k : ℕ} {a : ℂ} {R : ℕ → Row} {W : Row} {L : Dual} {P : RingC}

def vector (a : ℂ) (n : ℕ) (W : Row) := turn a n ∘ W

def restore (a : ℂ) (n : ℕ) : Row →ₗ[ℂ] Row where
  toFun W := undo a n ∘ W
  map_add' U V := by funext i; simp
  map_smul' k U := by funext i; simp

def reciprocal (a : ℂ) (R : ℕ → Row) (k : ℕ) := vector a (2*(k+1)) (R k)

def transported (a : ℂ) (d : ℕ) (L : Dual) : Dual := L.comp (restore a (2*d))

lemma vector_bound (a : ℂ) (h : Bounded n W) : Bounded n (vector a n W) :=
  fun i => turn_deg a (h i)

lemma restore_smul (a : ℂ) (h : Bounded m W) (hp : P.natDegree ≤ n) :
    restore a (n+m) (P • vector a m W) = undo a n P • W := by
  funext i
  change undo a (n+m) (P * turn a m (W i)) = undo a n P * W i
  rw [undo_mul a hp (turn_deg a (h i)),undo_turn]

lemma transport (a : ℂ) (h : ∀ k ≤ 6, Bounded (2*(k+1)) (R k))
    (ht : Tests d R L) : Tests d (reciprocal a R) (transported a d L) := by
  intro k hk P hp
  let n := 2*d - 2*(k+1)
  have hn : P.natDegree ≤ n := by unfold n; omega
  have he : 2*d = n + 2*(k+1) := by unfold n; omega
  rw [transported,LinearMap.comp_apply,he,reciprocal,restore_smul a (h k hk) hn]
  exact ht _ hk _ ((Nat.add_le_add_right (undo_deg a hn) _).trans_eq he.symm)

lemma kills_of_transport (hz : Kills d (transported a d L)) : Kills d L := by
  intro W hw
  have hx := hz _ (vector_bound a hw)
  have he : restore a (2*d) (vector a (2*d) W) = W :=
    funext fun i => undo_turn a _ (W i)
  rwa [transported,LinearMap.comp_apply,he] at hx

end Heat.Helmholtz.Conic
