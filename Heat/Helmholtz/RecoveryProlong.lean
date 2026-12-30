module

public import Heat.Helmholtz.RecoveryLeading

@[expose] public section

/-! Each higher spatial symbol reduces to the second-order injectivity calculation by Cartesian differentiation. -/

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


lemma diff_walk_eq (x : Point) (A : Vec p) (f : germs p) :
    diff x (walk A f) = walk (fun i => diff x (A i)) f + walk A (diff x f) := by
  simp only [walk,dotProduct,diff_sum,diff_mul,Line.grad,comm x (axis _),
    Finset.sum_add_distrib]

lemma principal_diff (hf : f ∈ jet I (n+1)) (A : Vec p) (x : Point) :
    modI (jet I n) (diff x (walk A f)) = modI (jet I n) (walk A (diff x f)) := by
  rw [diff_walk_eq,map_add,zero_of_mem (lower_walk hf _),zero_add]

lemma principal_mul (hf : f ∈ jet I (n+1)) (A : Vec p) (x : Point) (c : germs p) :
    modI (jet I n) (diff x (c*walk A f)) = modI (jet I n) (c*walk A (diff x f)) := by
  rw [diff_mul,map_add,map_mul,zero_of_mem (lower_walk hf _),mul_zero,zero_add,
    map_mul,principal_diff hf,map_mul]

lemma Principal.lower (h : Principal I (n+1) A B u v f g)
    (hf : f ∈ jet I (n+1)) (hg : g ∈ jet I (n+1)) (x : Point) :
    Principal I n A B u v (diff x f) (diff x g) := by
  constructor
  · apply mem_of_zero
    have hh := zero_of_mem (Recovery.lower h.first x)
    rw [diff_sub,map_sub,principal_diff hf,principal_mul hg] at hh
    rwa [map_sub]
  apply mem_of_zero
  have hh := zero_of_mem (Recovery.lower h.second x)
  rw [diff_sub,diff_add,map_sub,map_add,principal_diff hg,principal_diff hf,principal_mul hg] at hh
  rwa [map_sub,map_add]

theorem Frame.prolong (h : Frame A B c d u v t) (hs : Stable I (A ⨯₃ B))
    (hf : f ∈ jet I (n+1)) (hg : g ∈ jet I (n+1))
    (hl : Line.lap f ∈ jet I n) (hk : Line.lap g ∈ jet I n)
    (hh : Principal I (n+1) A B u v f g) :
    f ∈ jet I (n+2) ∧ g ∈ jet I (n+2) := by
  induction n generalizing f g with
  | zero => exact h.second hs hf hg hl hk hh
  | succ n ih =>
    have he (x : Point) : diff x f ∈ jet I (n+2) ∧ diff x g ∈ jet I (n+2) :=
      ih (lower hf x) (lower hg x) (by rw [lap_diff]; exact lower hl x)
        (by rw [lap_diff]; exact lower hk x) (hh.lower hf hg x)
    exact ⟨at_succ.mpr ⟨hf,fun x => (he x).1⟩,at_succ.mpr ⟨hg,fun x => (he x).2⟩⟩

end Heat.Helmholtz.Recovery
