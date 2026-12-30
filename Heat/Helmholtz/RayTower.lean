module

public import Heat.Helmholtz.RayJacobian

@[expose] public section

/-! Extract the seven homogeneous tensor equations by Laplacian reduction at an arbitrary marked point. -/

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

lemma iter_zero (p : Ω → Point) (k : ℕ) : lap^[k] (0 : Batch p) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,lap_zero]

lemma trace_rows (hv : Probe (readAt p) s u x v)
    (h : ∀ i, Graded s u x v m (n+1) (A i) (U i)) (hm : m < n)
    (hj : jacobian A = 0) (k : ℕ) (hk : k ≤ m) :
    Line.lap^[k] (Line.terms (Conic.adj (readVec A x)) (Line.expand U)) ∈
      vanish (p x) (n-k) := by
  have he := (jacobian_grade h hm).top k hk
  rw [hj,iter_zero] at he
  exact he.base hv Jet.zero

lemma high_rows (hv : Probe (readAt p) s u x v)
    (h : ∀ i, Graded s u x v m (n+1) (A i) (U i)) (hm : m < n)
    (hj : jacobian A = 0) (he : ∀ i, Line.Eigen 0 (U i)) (hh : ∀ i, U i ∈ vanish (p x) n)
    (k : ℕ) (hk : k ≤ m) :
    Conic.tower k (Conic.adj (readVec A x)) (Line.expand U) ∈ vanish (p x) (n-k) := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+k+1 := ⟨n-k-1,by omega⟩
  have ht := trace_rows hv h hm hj k hk
  rw [show j+k+1-k = j+1 by omega] at ht ⊢
  exact Conic.extract_tower k (Line.expand_eigen (μ:=fun _ => 0) he) (Line.expand_order hh) ht

end Ray

end Heat.Helmholtz.Rational
