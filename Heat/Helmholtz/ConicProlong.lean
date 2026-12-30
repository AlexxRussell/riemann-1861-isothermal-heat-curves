module

public import Heat.Helmholtz.LineTwelve

@[expose] public section

/-! All reduced Laplacian rows follow from the exact Helmholtz product identity. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


universe u
variable {p : Point} {n k : ℕ} {f g : germs p}

def tower : ℕ → {ι : Type u} → [Fintype ι] → (ι → germs p) → (ι → germs p) → germs p
  | 0, _, _, A, H => terms A H
  | k+1, _, _, A, H => tower k (expand A) (expand H)

lemma iter_add (k : ℕ) (f g : germs p) : Line.lap^[k] (f+g) = Line.lap^[k] f + Line.lap^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,Line.lap_add]

lemma iter_order (h : f ∈ vanish p (n+2*k)) : Line.lap^[k] f ∈ vanish p n := by
  induction k generalizing n with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply lap_order
    apply ih
    rwa [show n+2+2*k = n+2*(k+1) by omega]

variable {ι : Type u} [Fintype ι] {μ : ι → ℝ} {A H : ι → germs p}

lemma iter_terms (k : ℕ) (he : ∀ i, Eigen (μ i) (H i))
    (hh : ∀ i, H i ∈ vanish p (n+k)) (A : ι → germs p) :
    Line.lap^[k] (terms A H) ∈ vanish p n := by
  induction k generalizing ι with
  | zero => exact terms_order A hh
  | succ k ih =>
    rw [Function.iterate_succ_apply,lap_terms he,iter_add,iter_add]
    have h₁ := ih he (fun i => down (hh i)) (evolve μ A)
    have h₂ := ih (expand_eigen he) (expand_order hh) (expand A)
    exact (vanish p _).add_mem h₁ ((vanish p _).add_mem h₂ h₂)

theorem extract_tower (k : ℕ) (he : ∀ i, Eigen (μ i) (H i))
    (hh : ∀ i, H i ∈ vanish p (n+k)) (ht : Line.lap^[k] (terms A H) ∈ vanish p (n+1)) :
    tower k A H ∈ vanish p (n+1) := by
  induction k generalizing ι with
  | zero => exact ht
  | succ k ih =>
    rw [Function.iterate_succ_apply,lap_terms he,iter_add,iter_add] at ht
    have h₁ := iter_terms (n := n+1) k he (fun i => by
      rw [show n+1+k = n+(k+1) by omega]
      exact hh i) (evolve μ A)
    rw [tower]
    apply ih (expand_eigen he) (expand_order hh)
    apply halve
    simpa only [add_sub_cancel_left] using (vanish p _).sub_mem ht h₁

theorem high_rows (k : ℕ) (hk : k < n) (he : ∀ i, Eigen (μ i) (H i))
    (hh : ∀ i, H i ∈ vanish p n) (M : ι × Fin 3 → germs p)
    (ht : terms M (expand H) ∈ vanish p (n+n-1)) :
    tower k M (expand H) ∈ vanish p (n-k) := by
  obtain ⟨m,hm⟩ : ∃ m, n = m+k+1 := ⟨n-k-1,by omega⟩
  subst n
  rw [show m+k+1-k = m+1 by omega]
  apply extract_tower k (expand_eigen he) (expand_order hh)
  apply iter_order (k := k)
  exact restrict ht (by omega)

end Heat.Helmholtz.Conic
