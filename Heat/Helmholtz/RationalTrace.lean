module

public import Heat.Helmholtz.RationalLabel

@[expose] public section

/-! Probes keep track of the two spatial second derivatives and the derivative of the Laplacian separately. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

structure Trace (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (f : Batch p) (H : Fin 3 → Fin 3 → ℝ) (T : Fin 3 → ℝ) : Prop where
  first : Jet s 1 f
  lap : Known (readAt p) s (Rational.lap f)
  second : ∀ i j, Lead (readAt p) s u x v (d i (d j f)) (H i j)
  third : ∀ i, Lead (readAt p) s u x v (d i (Rational.lap f)) (T i)

lemma jet_lap (hf : Jet s 2 f) : Known (readAt p) s (lap f) := by
  rw [lap_sum]
  exact Known.sum fun i => ((hf.lower i).lower i).base

lemma no_trace (hf : Jet s 2 f) (hl : Jet s 1 (lap f)) : Trace s u x v f 0 0 :=
  ⟨hf.down,hl.base,fun i j => ((hf.lower j).lower i).base.lead,fun i => (hl.lower i).base.lead⟩

lemma lap_add (f g : Batch p) : lap (f+g) = lap f+lap g :=
  funext fun _ => Line.lap_add _ _

lemma Trace.add (hf : Trace s u x v f H T) (hg : Trace s u x v g K U) :
    Trace s u x v (f+g) (H+K) (T+U) := by
  refine ⟨hf.first.add hg.first,by rw [lap_add];exact hf.lap.add hg.lap,fun i j => ?_,fun i => ?_⟩
  · rw [d_add,d_add]
    exact (hf.second i j).add (hg.second i j)
  rw [lap_add,d_add]
  exact (hf.third i).add (hg.third i)

lemma Trace.sum {L : Type*} [Fintype L] {F : L → Batch p} {R : L → Fin 3 → Fin 3 → ℝ}
    {S : L → Fin 3 → ℝ} (h : ∀ i, Trace s u x v (F i) (R i) (S i)) :
    Trace s u x v (∑ i, F i) (∑ i, R i) (∑ i, S i) := by
  classical
  generalize (Finset.univ : Finset L) = M
  induction M using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply no_trace Jet.zero
    rw [lap_sum]
    simp only [d_zero,Finset.sum_const_zero]
    exact Jet.zero
  | @insert i M hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def crossTerm (x : Ω) (f : Batch p) (K : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :=
  ∑ j, readAt p x (d j f) * K i j

lemma Trace.gram (hf : Trace s u x v f H T) (hg : Trace s u x v g K U) (i : Fin 3) :
    Lead (readAt p) s u x v (d i (Rational.gram f g))
      (crossTerm x g H i + crossTerm x f K i) := by
  rw [crossTerm,crossTerm,← Finset.sum_add_distrib,Rational.gram,dotProduct,d_sum]
  apply Lead.sum
  intro j
  rw [d_mul]
  have hh := ((hf.second i j).right (hg.first.lower j).base).add
    ((hg.second i j).left (hf.first.lower j).base)
  rw [mul_comm (H i j)] at hh
  exact hh

end Heat.Helmholtz.Rational
