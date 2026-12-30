module

public import Heat.Helmholtz.StiffFiltered

@[expose] public section

/-! The third trace of the spatial correction vanishes in the degree-five comparison. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Line (terms)
variable {C : Fin 3 → germs o} {H V : germs o} {η : ℝ}


lemma Filtered.zero (o : Point) (n : ℕ) : Filtered (0 : germs o) n := by
  constructor <;> simp only [Ray.trace_zero,zero_mem]

lemma Filtered.sum {ι : Type*} [Fintype ι] {u : ι → germs o}
    (h : ∀ i, Filtered (u i) n) : Filtered (∑ i,u i) n := by
  classical
  generalize (Finset.univ : Finset ι) = X
  induction X using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact .zero _ _
  | @insert i X hi ih => rw [Finset.sum_insert hi];exact (h i).add ih

lemma Filtered.down (h : Filtered F (n+1)) : Filtered F n :=
  ⟨Line.down h.now,Line.down h.once,Line.down h.twice⟩

lemma Filtered.grad (h : Filtered F (n+1)) (i : Fin 3) : Filtered (Line.grad F i) n := by
  constructor
  · exact Line.lower h.now _
  · rw [Line.grad,Line.lap_diff]
    exact Line.lower h.once _
  rw [Line.grad,Line.lap_diff,Line.lap_diff]
  exact Line.lower h.twice _

lemma trace_linear (h : Filtered F 2) (ht : Filtered (Line.lap F) 1)
    (C : Fin 3 → germs o) : Filtered (Line.lap (terms C (Line.grad F))) 0 := by
  rw [terms,Line.lap_sum]
  apply Filtered.sum
  intro i
  rw [ScalarJet.trace_mul]
  have hh : Filtered (Line.lap (Line.grad F i)) 0 := by
    rw [Line.grad,Line.lap_diff]
    exact ht.grad i
  exact (((h.grad i).down.mul _).add (hh.mul _)).add
    (Filtered.sum fun j => ((h.grad i).grad j).mul _)

lemma third_trace (h : V ∈ vanish o 3) (ht : Line.lap V = 0) (he : F ∈ vanish o 4)
    (hf : Line.lap F = Null.const o η * V) (C : Fin 3 → germs o) :
    Line.lap (Line.lap (Line.lap (V - terms C (Line.grad F)))) ∈ vanish o 0 := by
  have hv : Filtered V 1 := ⟨h,by rw [ht];exact zero_mem _,by rw [ht,Ray.trace_zero];exact zero_mem _⟩
  have hf' : Filtered (Line.lap F) 1 := by rw [hf];exact hv.mul _
  have hu : Filtered F 2 := ⟨he,hf'.now,hf'.once⟩
  rw [Recovery.lap_sub,ht,zero_sub]
  have hz := (trace_linear hu hf' C).twice
  rw [←zero_sub,Recovery.lap_sub,Recovery.lap_sub,Ray.trace_zero,Ray.trace_zero,zero_sub]
  exact neg_mem hz

end Stiff

end Heat.Helmholtz.Rational
