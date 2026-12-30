module

public import Heat.Helmholtz.InverseGeneric

@[expose] public section

/-! Real homogeneous model jets. The recurrence is the real part of c (w · (x − p))^d / d!. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


def delta (p : Point) (i : Fin 3) : germs p :=
  Null.atPoint (anaCoord (A := fun x => x) (x := p) analyticAt_id i) - const p (p i)

lemma delta_zero (p : Point) (i : Fin 3) : delta p i ∈ vanish p 0 :=
  zero_jet.mpr (by simp [delta])

lemma delta_diff (p : Point) (i j : Fin 3) :
    diff (axis j) (delta p i) = if i = j then 1 else 0 := by
  rw [delta,diff_sub,diff_const,sub_zero,value]
  have he : ∀ y, D (axis j) (fun x => x i) y = axis j i := by
    intro y
    rw [D_coord (A := fun x => x) (h := analyticAt_id),D_id]
  suffices diff (axis j) (Null.atPoint
      (anaCoord (A := fun x => x) (x := p) analyticAt_id i)) = const p (axis j i) by
    rw [value] at this
    rw [this]
    simp [axis,Pi.single_apply,apply_ite]
  rw [value]
  exact (eq_iff _ analyticAt_const).mpr (Eventually.of_forall he)

def model (p : Point) (w : Direction) : ℕ → ℂ → germs p
  | 0,c => const p c.re
  | n+1,c => ((n:ℝ)+1)⁻¹ • ∑ i, delta p i * model p w n (c*w i)

lemma model_add (p : Point) (w : Direction) (n : ℕ) (a b : ℂ) :
    model p w n (a+b) = model p w n a + model p w n b := by
  induction n generalizing a b with
  | zero => simp [model]
  | succ n ih => simp only [model,add_mul,ih,mul_add,Finset.sum_add_distrib,smul_add]

lemma model_smul (p : Point) (w : Direction) (n : ℕ) (r : ℝ) (a : ℂ) :
    model p w n (r • a) = r • model p w n a := by
  induction n generalizing a with
  | zero => simp [model,scalar]
  | succ n ih =>
    rw [model,model,smul_comm r]
    simp only [smul_mul_assoc,ih,Finset.smul_sum,mul_smul_comm]

lemma model_zero (p : Point) (w : Direction) (n : ℕ) : model p w n 0 = 0 := by
  simpa using model_smul p w n 0 0

lemma model_star (p : Point) (w : Direction) (n : ℕ) (a : ℂ) :
    model p (star w) n (star a) = model p w n a := by
  induction n generalizing a with
  | zero => simp [model]
  | succ n ih => simp only [model,Pi.star_apply,←star_mul',ih]

end Heat.Helmholtz.Wave
