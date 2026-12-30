module

public import Heat.Helmholtz.UmbilicGerm
public import Heat.Helmholtz.PencilUniqueness

@[expose] public section

/-! Spatial orders of contact relative to an arbitrary ideal. Cartesian derivatives suffice. -/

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


def jet (I : Ideal (germs p)) : ℕ → Ideal (germs p)
  | 0 => I
  | n+1 => Line.prolong (jet I n)

lemma at_zero : f ∈ jet I 0 ↔ f ∈ I := Iff.rfl

lemma at_succ : f ∈ jet I (n+1) ↔ f ∈ jet I n ∧ ∀ v, diff v f ∈ jet I n :=
  Iff.rfl

lemma down (hf : f ∈ jet I (n+1)) : f ∈ jet I n := (at_succ.mp hf).1

lemma lower (hf : f ∈ jet I (n+1)) (v : Point) : diff v f ∈ jet I n :=
  (at_succ.mp hf).2 v

lemma small (hf : f ∈ jet I n) (h : k ≤ n) : f ∈ jet I k := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih (down hf)

lemma base (hf : f ∈ jet I n) : f ∈ I := at_zero.mp (small hf (Nat.zero_le _))

lemma lower_grad (hf : f ∈ jet I (n+1)) (i : Fin 3) : Line.grad f i ∈ jet I n :=
  lower hf (axis i)

lemma dot_mem (A : Vec p) (h : ∀ i, B i ∈ I) : A ⬝ᵥ B ∈ I :=
  Ideal.sum_mem _ fun i _ => I.mul_mem_left _ (h i)

lemma lower_walk (hf : f ∈ jet I (n+1)) (A : Vec p) : walk A f ∈ jet I n :=
  dot_mem A (lower_grad hf)

lemma diff_walk (w : Point) (f : germs p) :
    diff w f = walk (fun i => const p (w i)) f := by
  obtain ⟨F,hF,rfl⟩ := rep f
  have he : AnalyticAt ℝ (fun _ : Point => w) p := analyticAt_const
  change diff w (Null.atPoint hF) = pack he ⬝ᵥ Line.grad (Null.atPoint hF)
  rw [value,grad_at,dot_pack,eq_iff]
  filter_upwards [hF.eventually_analyticAt] with x hx
  exact (D_grad w hx).trans (dotProduct_comm _ _)

lemma raise (hf : f ∈ jet I n) (hg : ∀ i, Line.grad f i ∈ jet I n) : f ∈ jet I (n+1) := by
  refine at_succ.mpr ⟨hf,fun v => ?_⟩
  rw [diff_walk]
  exact dot_mem _ hg

lemma jet_mono {I K : Ideal (germs p)} (h : I ≤ K) (n : ℕ) : jet I n ≤ jet K n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact fun _ hf => at_succ.mpr ⟨ih (down hf),fun v => ih (lower hf v)⟩

lemma jet_point (p : Point) (n : ℕ) : jet (vanish p 0) n = vanish p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jet,ih]; rfl

end Heat.Helmholtz.Recovery
