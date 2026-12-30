module

public import Heat.Helmholtz.RationalBatch

@[expose] public section

/-! Tracking the order to which all spatial derivatives have a common rational formula. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

def Jet (s : I → Batch p) : ℕ → Batch p → Prop
  | 0, f => Known (readAt p) s f
  | n+1, f => Known (readAt p) s f ∧ ∀ i, Jet s n (d i f)

lemma Jet.base (h : Jet s n f) : Known (readAt p) s f := by
  cases n
  · exact h
  exact h.1

lemma Jet.lower (h : Jet s (n+1) f) (i : Fin 3) : Jet s n (d i f) := h.2 i

lemma Jet.down (h : Jet s (n+1) f) : Jet s n f := by
  induction n generalizing f with
  | zero => exact h.base
  | succ n ih => exact ⟨h.base,fun i => ih (h.lower i)⟩

lemma Jet.le (h : Jet s n f) (hk : k ≤ n) : Jet s k f := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.down

lemma Jet.up (h : Known (readAt p) s f) (he : ∀ i, Jet s n (d i f)) : Jet s (n+1) f :=
  ⟨h,he⟩

lemma d_zero (p : Ω → Point) (i : Fin 3) : d i (0 : Batch p) = 0 :=
  funext fun _ => Line.diff_zero _

lemma Jet.zero : Jet s n 0 := by
  induction n with
  | zero => exact Known.zero
  | succ n ih => exact ⟨Known.zero,fun i => by rw [d_zero];exact ih⟩

lemma Jet.fixed (hf : Known (readAt p) s f) (hd : ∀ i, d i f = 0) (n : ℕ) : Jet s n f := by
  cases n
  · exact hf
  exact ⟨hf,fun i => by rw [hd];exact Jet.zero⟩

lemma Jet.add (hf : Jet s n f) (hg : Jet s n g) : Jet s n (f+g) := by
  induction n generalizing f g with
  | zero => exact hf.base.add hg.base
  | succ n ih =>
    exact ⟨hf.base.add hg.base,fun i => by rw [d_add];exact ih (hf.lower i) (hg.lower i)⟩

lemma Jet.sub (hf : Jet s n f) (hg : Jet s n g) : Jet s n (f-g) := by
  induction n generalizing f g with
  | zero => exact hf.base.sub hg.base
  | succ n ih =>
    exact ⟨hf.base.sub hg.base,fun i => by rw [d_sub];exact ih (hf.lower i) (hg.lower i)⟩

lemma Jet.mul (hf : Jet s n f) (hg : Jet s n g) : Jet s n (f*g) := by
  induction n generalizing f g with
  | zero => exact hf.base.mul hg.base
  | succ n ih =>
    refine ⟨hf.base.mul hg.base,fun i => ?_⟩
    rw [d_mul]
    exact (ih (hf.lower i) hg.down).add (ih hf.down (hg.lower i))

lemma Jet.sum {J : Type*} [Fintype J] {F : J → Batch p} (h : ∀ i, Jet s n (F i)) :
    Jet s n (∑ i, F i) := by
  classical
  generalize (Finset.univ : Finset J) = H
  induction H using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Jet.zero
  | @insert i H hi ih => rw [Finset.sum_insert hi];exact (h i).add ih

lemma Jet.gram (hf : Jet s (n+1) f) (hg : Jet s (n+1) g) :
    Jet s n (Rational.gram f g) :=
  Jet.sum fun i => (hf.lower i).mul (hg.lower i)

end Heat.Helmholtz.Rational
