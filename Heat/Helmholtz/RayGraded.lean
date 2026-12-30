module

public import Heat.Helmholtz.RayProduct

@[expose] public section

/-! Each reduced Laplacian consumes only one spatial jet level on products of eigenmodes. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

def Graded (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ) :
    ℕ → ℕ → Batch p → germs (p x) → Prop
  | 0,n,f,F => Sense s u x v n f F
  | m+1,n,f,F => Sense s u x v n f F ∧ Graded s u x v m (n-1) (lap f) (Line.lap F)

lemma Graded.now (h : Graded s u x v m n f F) : Sense s u x v n f F := by
  cases m
  · exact h
  exact h.1

lemma Graded.next (h : Graded s u x v (m+1) (n+1) f F) :
    Graded s u x v m n (lap f) (Line.lap F) := h.2

lemma Graded.short (h : Graded s u x v (m+1) n f F) : Graded s u x v m n f F := by
  induction m generalizing n f F with
  | zero => exact h.now
  | succ m ih => exact ⟨h.now,ih h.2⟩

lemma Graded.down (h : Graded s u x v m (n+1) f F) (hm : m ≤ n) :
    Graded s u x v m n f F := by
  induction m generalizing n f F with
  | zero => exact h.now.down
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => exact ⟨h.now.down,ih h.next (by omega)⟩

lemma Graded.grad (h : Graded s u x v m (n+1) f F) (hm : m ≤ n) (i : Fin 3) :
    Graded s u x v m n (d i f) (Line.grad F i) := by
  induction m generalizing n f F with
  | zero => exact h.now.grad i
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨h.now.grad i,?_⟩
      rw [lap_d,Line.grad,Line.lap_diff]
      exact ih h.next (by omega)

lemma Graded.top (h : Graded s u x v m n f F) (k : ℕ) (hk : k ≤ m) :
    Sense s u x v (n-k) (lap^[k] f) (Line.lap^[k] F) := by
  induction k generalizing n m f F with
  | zero => exact h.now
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,show n-(k+1)=n-1-k by omega]
      exact ih h.2 (by omega)

end Ray

end Heat.Helmholtz.Rational
