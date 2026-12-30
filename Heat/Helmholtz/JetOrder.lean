module

public import Heat.Helmholtz.JetPrincipal

@[expose] public section

/-! Spatial jet agreement turns the two-index estimates into ordinary vanishing orders. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}

variable {C : Fin 3 → germs p} {D : germs p} {N M : ℕ}


def Matched (S : System p) (N M : ℕ) :=
  S.f ∈ vanish p N ∧ ∀ j ≤ M, evaluate p (S.X j) = 0

lemma Matched.profile (h : Matched S N M) (j k : ℕ) (hn : k ≤ N) (hm : j+k ≤ M) :
    S.X j ∈ vanish p k := by
  induction k generalizing j with
  | zero => exact zero_jet.mpr (h.2 _ hm)
  | succ k ih =>
    apply Line.next (h.2 _ (by omega))
    intro t
    rw [S.chain]
    exact (vanish p k).add_mem
      ((vanish p k).mul_mem_left _ (ih (j+1) (by omega) (by omega)))
      ((vanish p k).mul_mem_left _ (lower (restrict h.1 hn) t))

lemma Matched.second (h : Matched S N M) (a : Model S C D) (hl : N+1 ≤ M)
    (k : ℕ) (hk : k+1 ≤ N) : S.g ∈ vanish p k := by
  have hb : Err S 0 1 (S.g - terms C (Line.grad S.f) - D*S.X 2) := a.identity
  have hh : ∀ m n (w : germs p), Err S m n w → m = 0 → n ≤ 1 → w ∈ vanish p k := by
    intro m n w hw
    induction hw with
    | zero => exact fun _ _ => (vanish p k).zero_mem
    | f => exact fun _ _ => restrict h.1 (by omega)
    | g he => intros; omega
    | profile he => exact fun _ _ => h.profile _ k (by omega) (by omega)
    | add _ _ ih ij => exact fun h₀ h₁ => (vanish p k).add_mem (ih h₀ h₁) (ij h₀ h₁)
    | mul c _ ih => exact fun h₀ h₁ => (vanish p k).mul_mem_left _ (ih h₀ h₁)
    | step => intros; omega
    | up _ _ _ ih => intros; exact ih (by omega) (by omega)
  have hc : terms C (Line.grad S.f) ∈ vanish p k :=
    terms_order C (fun i => lower (restrict h.1 hk) (axis i))
  have hd := (vanish p k).mul_mem_left D (h.profile 2 k (by omega) (by omega))
  simpa only [sub_add_cancel] using (vanish p k).add_mem
    ((vanish p k).add_mem (hh _ _ _ hb rfl le_rfl) hd) hc

lemma Matched.bound (h : Matched S N M) (a : Model S C D) (hl : N+1 ≤ M)
    (hu : Err S n m u) (hn : n+k ≤ N) (hm : m+k ≤ M) : u ∈ vanish p k :=
  hu.order h.1 (h.second a hl) h.profile hn hm

lemma Matched.harmonic (h : Matched S N M) (a : Model S C D) (hl : N+1 ≤ M) :
    TraceFree N S.f := by
  intro k hk
  rw [S.drift]
  exact (vanish p k).add_mem ((vanish p k).mul_mem_left _ (restrict h.1 hk.le))
    ((vanish p k).mul_mem_left _ (h.second a hl k hk))

lemma divide (he : evaluate p u ≠ 0) (h : u*v ∈ vanish p k) : v ∈ vanish p k := by
  obtain ⟨w,hw⟩ := Conic.inverse_of_value he
  simpa only [← mul_assoc,hw,one_mul] using (vanish p k).mul_mem_left w h

lemma Matched.forward (h : Matched S N M) (a : Model S C D)
    (hk : k+1 ≤ N) (hx : S.X j ∈ vanish p (k+1)) : S.X (j+1) ∈ vanish p k := by
  have hh : Conic.RegularGerm S.r := by
    by_contra hn
    unfold Conic.RegularGerm at hn
    push Not at hn
    exact a.speed (by simp [System.W,hn])
  obtain ⟨i,hi⟩ := hh
  apply divide hi
  have he := lower hx (axis i)
  rw [S.chain] at he
  have ht := (vanish p k).mul_mem_left (S.H j) (lower (restrict h.1 hk) (axis i))
  simpa only [add_sub_cancel_right,Line.grad] using (vanish p k).sub_mem he ht

end Heat.Helmholtz.ScalarJet
