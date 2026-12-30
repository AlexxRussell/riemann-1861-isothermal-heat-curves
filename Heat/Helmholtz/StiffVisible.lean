module

public import Heat.Helmholtz.StiffBundle

@[expose] public section

/-! Recovering the lower derivatives of the second mode from the scalar data. -/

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

variable {D : Bundle p} {α : ℝ}


structure Visible (s : I → Batch p) (D : Bundle p) (k : ℕ) : Prop where
  size : 7 ≤ k
  label : Jet s 4 D.r
  profile : ∀ j, j < k → Known (readAt p) s (D.X j)
  mu : Known (readAt p) s (const p D.mu)
  nu : Known (readAt p) s (const p D.nu)
  sigma : Known (readAt p) s (const p D.sigma)
  eta : Known (readAt p) s (const p D.eta)
  delta : Known (readAt p) s (const p D.delta)

namespace Visible

lemma more (h : Visible s D k) (ht : Known (readAt p) s (D.X k)) : Visible s D (k+1) := by
  refine { h with size := h.size.trans (Nat.le_succ _), profile := ?_ }
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|he
  · exact ht
  exact h.profile _ he

lemma tower (h : Visible s D k) (hn : n ≤ 4) (hj : j+n < k) : Jet s n (D.X j) := by
  induction n generalizing j with
  | zero => exact h.profile _ hj
  | succ n ih =>
    apply Jet.up (h.profile _ (by omega))
    intro i
    rw [D.chain]
    exact (ih (by omega) (by omega)).mul ((h.label.le hn).lower i)

lemma pressure (h : Visible s D k) : Jet s 3 D.Q := by
  have hs := h.size
  exact (Jet.fixed h.delta (d_const _ _) 3).sub
    ((Jet.fixed h.eta (d_const _ _) 3).mul (h.tower (by decide) (by omega)))

lemma speed (h : Visible s D k) : Jet s 3 D.W := h.label.gram h.label

lemma other (h : Visible s D k) : Jet s 3 D.b := by
  have hs := h.size
  apply h.pressure.cancel D.pressure
  rw [show D.Q * D.b = D.X 2 * D.W -
    (const p D.sigma * D.X 0 - const p D.mu * D.r * D.X 1) by rw [D.energy,add_sub_cancel_left]]
  exact ((h.tower (by decide) (by omega)).mul h.speed).sub
    (((Jet.fixed h.sigma (d_const _ _) 3).mul (h.tower (by decide) (by omega))).sub
      (((Jet.fixed h.mu (d_const _ _) 3).mul h.label.down).mul (h.tower (by decide) (by omega))))

lemma drift (h : Visible s D k) : Jet s 3 (lap D.r) := by
  rw [D.drift]
  exact ((Jet.fixed h.mu (d_const _ _) 3).mul h.label.down).add
    ((Jet.fixed h.eta (d_const _ _) 3).mul h.other)

end Visible

end Stiff

end Heat.Helmholtz.Rational
