module

public import Heat.Helmholtz.RecoveryOrder

@[expose] public section

/-! The ideal of germs flat along an integral curve, defined without choosing a parametrization. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}


def advance (V : Vec p) (I : Ideal (germs p)) : Ideal (germs p) where
  carrier := {f | f ∈ I ∧ walk V f ∈ I}
  zero_mem' := ⟨I.zero_mem,by rw [walk_zero]; exact I.zero_mem⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨I.add_mem hf hg,by rw [walk_add]; exact I.add_mem hf' hg'⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    change c*f ∈ I ∧ walk V (c*f) ∈ I
    rw [walk_mul]
    exact ⟨I.mul_mem_left c hf,I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hf')⟩

lemma mem_advance : f ∈ advance V I ↔ f ∈ I ∧ walk V f ∈ I := Iff.rfl

def strand (V : Vec p) : ℕ → Ideal (germs p)
  | 0 => vanish p 0
  | n+1 => advance V (strand V n)

def flat (V : Vec p) := ⨅ n, strand V n

lemma mem_flat : f ∈ flat V ↔ ∀ n, f ∈ strand V n := by
  simp [flat]

lemma stable (hf : f ∈ flat V) : walk V f ∈ flat V :=
  mem_flat.mpr fun n => (mem_advance.mp ((mem_flat.mp hf) (n+1))).2

lemma flat_le (V : Vec p) : flat V ≤ vanish p 0 :=
  fun _ hf => mem_flat.mp hf 0

lemma strand_zero : f ∈ strand V 0 ↔ evaluate p f = 0 := zero_jet

lemma strand_succ : f ∈ strand V (n+1) ↔ f ∈ strand V n ∧ walk V f ∈ strand V n :=
  mem_advance

lemma jet_flat : f ∈ jet (flat V) k ↔ ∀ n, f ∈ jet (strand V n) k := by
  induction k generalizing f with
  | zero => exact mem_flat
  | succ k ih =>
    simp only [at_succ,ih]
    exact ⟨fun h n => ⟨h.1 n,fun w => h.2 w n⟩,fun h => ⟨fun n => (h n).1,fun w n => (h n).2 w⟩⟩

lemma jet_vanish (hf : f ∈ jet (flat V) n) : f ∈ vanish p n := by
  rw [←jet_point]
  exact jet_mono (flat_le V) n hf

lemma strand_le (V : Vec p) (n : ℕ) : strand V n ≤ vanish p 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun _ hf => ih (strand_succ.mp hf).1

lemma flat_of_basic (hf : evaluate p f = 0) (he : walk V f = 0) : f ∈ flat V := by
  apply mem_flat.mpr
  intro n
  induction n with
  | zero => exact strand_zero.mpr hf
  | succ n ih =>
    rw [strand_succ,he]
    exact ⟨ih,(strand V n).zero_mem⟩

end Heat.Helmholtz.Recovery
