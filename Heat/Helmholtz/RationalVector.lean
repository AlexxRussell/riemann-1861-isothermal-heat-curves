module

public import Heat.Helmholtz.RationalPush

@[expose] public section

/-! Vector operations on descended complex coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

open Elliptic (Q emb G ev)

variable {w : Batch p} {F G' T : ComplexBatch p} {X : Collection p}

variable {L M : ∀ x, Elliptic.V (p x)} {Z : ComplexBatch p}

lemma Clear.sum {K : Type*} [Fintype K] {u : K → ComplexBatch p} (hf : ∀ i, Clear s n w (u i)) :
    Clear s n w (∑ i,u i) := by
  classical
  generalize (Finset.univ : Finset K) = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Clear.zero
  | @insert i S hi ih => rw [Finset.sum_insert hi];exact (hf i).add ih

def CFrame (s : I → Batch p) (n : ℕ) (w : Batch p) (L : ∀ x, Elliptic.V (p x)) :=
  ∀ i, Clear s n w (fun x => L x i)

lemma CFrame.le (h : CFrame s n w L) (hk : k ≤ n) : CFrame s k w L :=
  fun i => (h i).le hk

lemma CFrame.dot (hl : CFrame s n w L) (hm : CFrame s n w M) (hw : Scale s n w) :
    Clear s n w (fun x => L x ⬝ᵥ M x) := by
  convert Clear.sum (fun i => (hl i).mul (hm i) hw) using 1
  funext x
  simp only [dotProduct,Finset.sum_apply,Pi.mul_apply]

lemma CFrame.add (hl : CFrame s n w L) (hm : CFrame s n w M) :
    CFrame s n w (fun x => L x+M x) := fun i => (hl i).add (hm i)

lemma CFrame.sub (hl : CFrame s n w L) (hm : CFrame s n w M) :
    CFrame s n w (fun x => L x-M x) := fun i => (hl i).sub (hm i)

lemma CFrame.smul (hl : CFrame s n w L) (hf : Clear s n w F) (hw : Scale s n w) :
    CFrame s n w (fun x => F x • L x) := fun i => hf.mul (hl i) hw

lemma CFrame.cross (hl : CFrame s n w L) (hm : CFrame s n w M) (hw : Scale s n w) :
    CFrame s n w (fun x => L x ⨯₃ M x) := by
  intro i
  fin_cases i
  · exact ((hl 1).mul (hm 2) hw).sub ((hl 2).mul (hm 1) hw)
  · exact ((hl 2).mul (hm 0) hw).sub ((hl 0).mul (hm 2) hw)
  exact ((hl 0).mul (hm 1) hw).sub ((hl 1).mul (hm 0) hw)

lemma Clear.grad (hf : Clear s (n+1) w F) (hw : Scale s (n+1) w) :
    CFrame s n w (fun x => G (F x)) := hf.lower hw

lemma CFrame.hess (hl : CFrame s n w L) (hm : CFrame s n w M) (hf : Clear s (n+2) w F)
    (hw : Scale s (n+2) w) : Clear s n w (fun x => Elliptic.hess (F x) (L x) (M x)) := by
  have hD := hw.le (show n+1 ≤ n+2 by omega)
  have h₀ := hw.le (show n ≤ n+2 by omega)
  convert Clear.sum (fun i => Clear.sum (fun j =>
    (hl i).mul ((((hf.lower hw j).lower hD i).mul (hm j) h₀)) h₀)) using 1
  funext x
  simp only [Elliptic.hess_sum,Finset.sum_apply,Pi.mul_apply]

end Heat.Helmholtz.Rational
