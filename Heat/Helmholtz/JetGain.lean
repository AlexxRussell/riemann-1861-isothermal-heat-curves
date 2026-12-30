module

public import Heat.Helmholtz.JetOrder

@[expose] public section

/-! The second and third traces determine two further profile derivatives before the spatial step. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}

variable {C : Fin 3 → germs p} {D : germs p} {N M : ℕ}


lemma Matched.collect (h : Matched S N M) (a : Model S C D)
    (hk : k ≤ N) (hx : S.X j ∈ vanish p k) :
    evaluate p (S.X (j+k)) = 0 := by
  induction k generalizing j with
  | zero => exact eval_zero hx
  | succ k ih =>
    rw [show j+(k+1) = j+1+k from by omega]
    exact ih (by omega) (h.forward a hk hx)

lemma Matched.raise (h : Matched S N M) (a : Model S C D)
    (hk : k ≤ N) (he : j+k = M+1) (hx : S.X j ∈ vanish p k) : Matched S N (M+1) := by
  refine ⟨h.1,?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | hl
  · exact he ▸ h.collect a hk hx
  exact h.2 _ (by omega)

lemma Matched.fourth (h : Matched S (n+4) (n+6)) (a : Model S C D) :
    Matched S (n+4) (n+7) := by
  have ht := h.bound a (by omega) (k := n+1) a.trace2 (by omega) (by omega)
  have hl : terms (cubic S.η C) (expand (expand (Line.grad S.f))) ∈ vanish p (n+1) :=
    terms_order _ (fun i => lower (lower (lower h.1 _) _) _)
  apply h.raise a (k := n+1) (j := 6) (by omega) (by omega)
  apply divide (u := D*S.W*S.W) (by simp [a.pivot,a.speed])
  simpa only [add_sub_cancel_left] using (vanish p (n+1)).sub_mem ht hl

lemma Matched.fifth (h : Matched S (n+4) (n+7)) (a : Model S C D) :
    Matched S (n+4) (n+8) := by
  have ht := h.bound a (by omega) (k := n) a.trace3 (by omega) (by omega)
  apply h.raise a (k := n) (j := 8) (by omega) (by omega)
  exact divide (u := D*S.W*S.W*S.W) (by simp [a.pivot,a.speed]) ht

theorem principal (h : Matched S (n+4) (n+6)) (a : Model S C D) :
    Matched S (n+4) (n+8) ∧
      terms (quad S.η C) (expand (Line.grad S.f)) ∈ vanish p (n+3) ∧
      terms (cubic S.η C) (expand (expand (Line.grad S.f))) ∈ vanish p (n+2) := by
  have hh := (h.fourth a).fifth a
  refine ⟨hh,?_,?_⟩
  · have ht := hh.bound a (by omega) (k := n+3) a.trace1 (by omega) (by omega)
    have hl := (vanish p (n+3)).mul_mem_left (D*S.W) (hh.profile 4 (n+3) (by omega) (by omega))
    simpa only [add_sub_cancel_right] using (vanish p (n+3)).sub_mem ht hl
  have ht := hh.bound a (by omega) (k := n+2) a.trace2 (by omega) (by omega)
  have hl := (vanish p (n+2)).mul_mem_left (D*S.W*S.W) (hh.profile 6 (n+2) (by omega) (by omega))
  simpa only [add_sub_cancel_right] using (vanish p (n+2)).sub_mem ht hl

end Heat.Helmholtz.ScalarJet
