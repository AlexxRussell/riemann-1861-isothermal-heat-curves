module

public import Heat.Helmholtz.ConicPair

@[expose] public section

/-! Precise degree budgets for a pointwise seven-row uniqueness criterion. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {n k : ℕ} {H : Fin 3 → germs p}
  {A : Fin 3 × Fin 3 → germs p} {P : RingC} {μ : Fin 3 → ℝ}

abbrev Row := Fin 3 → RingC
abbrev Dual := Row →ₗ[ℂ] ℂ

def Tests (d : ℕ) (R : ℕ → Row) (L : Dual) :=
  ∀ k ≤ 6, ∀ P : RingC, P.natDegree + 2*(k+1) ≤ 2*d → L (P • R k) = 0

def Kills (d : ℕ) (L : Dual) := ∀ W, Bounded (2*d) W → L W = 0

lemma pair_row (hk : k < n) (hh : Layer n H)
    (ht : tower k A (expand H) ∈ vanish p (n-k))
    (hp : P.natDegree + 2*(k+1) ≤ 2*(n+1)) :
    pairing (n+1) H (P • principal A k) = 0 := by
  obtain ⟨d,hd⟩ : ∃ d, n = d+k+1 := ⟨n-k-1,by omega⟩
  subst n
  rw [show d+k+1-k = d+1 by omega] at ht
  have hb (i) : (P * bump k A i).natDegree ≤ 2*(d+k+1) :=
    (deg_mul (show P.natDegree ≤ 2*(d+1) by omega) (bump_degree A k i)).trans (by omega)
  exact (reduce hh hb).trans (annihilate k (more hh) ht (by omega))

lemma equations (hn : 7 ≤ n) (he : ∀ i, Eigen (μ i) (H i)) (hh : ∀ i, H i ∈ vanish p n)
    (ht : terms A (expand H) ∈ vanish p (n+n-1)) :
    Tests (n+1) (principal A) (pairing (n+1) H) := by
  intro k hk P hp
  exact pair_row (by omega) ⟨fun i => (he i).trace (hh i),hh⟩
    (high_rows k (by omega) he hh A ht) hp

def atom (j : Fin 3) (i : ℕ) : Row := fun r => if r = j then Polynomial.X^i else 0

lemma atom_degree (j : Fin 3) (i : ℕ) : Bounded i (atom j i) := by
  intro r
  by_cases h : r = j <;> simp [atom,h]

lemma pair_atom (d : ℕ) (H : Fin 3 → germs p) (j : Fin 3) (i : ℕ) :
    pairing d H (atom j i) = moment d (H j) i := by
  rw [pairing_apply,Finset.sum_eq_single j]
  · simp [atom,form_X]
  · intro r _ h
    simp [atom,h]
  simp

theorem raise (hh : Layer n H) (hz : Kills (n+1) (pairing (n+1) H)) :
    ∀ i, H i ∈ vanish p (n+1) := by
  intro j
  apply recover (hh.harmonic j) (hh.van j)
  intro i hi
  rw [← pair_atom]
  exact hz _ (fun r => (atom_degree j i r).trans hi)

end Heat.Helmholtz.Conic
