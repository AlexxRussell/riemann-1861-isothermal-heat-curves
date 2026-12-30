module

public import Heat.Helmholtz.StiffEighth

@[expose] public section

/-! Triangular systems of response germs with one additional known trace. -/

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

open Line (expand diff_sum lap_diff)
open Recovery (High)
open ScalarJet (advance quad cubic)
variable {ι : Type*} {U Y : ι → germs o}


structure Packet (η : ℝ) (C : Fin 3 → germs o) (n : ℕ) (U Y : ι → germs o) : Prop where
  drift : ∀ i, Line.lap (U i) = Null.const o η * Y i
  low : ∀ i, High (vanish o 0) n (U i)
  lead : ∀ i, High (vanish o 0) n (Y i - terms C (Line.grad (U i)))

lemma high_sum [Fintype ι] (h : ∀ i, High (vanish o 0) n (U i)) :
    High (vanish o 0) n (∑ i, U i) := by
  constructor
  · exact sum_mem fun i _ => (h i).ordinary
  rw [Line.lap_sum]
  exact sum_mem fun i _ => (h i).trace

lemma Packet.next (h : Packet η C (n+1) U Y) :
    Packet η C n (expand U) (expand Y) := by
  constructor
  · rintro ⟨i,j⟩
    simp only [expand,lap_diff,h.drift,diff_mul,diff_const,zero_mul,zero_add]
  · exact fun i => (h.low i.1).axis i.2
  rintro ⟨i,j⟩
  have ha := (h.lead i).axis j
  have hb : High (vanish o 0) n (∑ k, diff (axis j) (C k) * Line.grad (U i) k) :=
    high_sum fun k => ((h.low i).axis k).mul _
  convert ha.add hb using 1
  simp only [diff_sub,terms,diff_sum,diff_mul,Line.grad,expand,Null.comm (axis j) (axis _),
    Finset.sum_add_distrib]
  ring

lemma Packet.trace [Fintype ι] (h : Packet η C n U Y) (A : ι → germs o) :
    High (vanish o 0) n
      (Line.lap (terms A U) - terms (advance η C A) (expand U)) := by
  simp only [terms,Line.lap_sum,Fintype.sum_prod_type,←Finset.sum_sub_distrib]
  apply high_sum
  intro i
  rw [ScalarJet.trace_mul,h.drift]
  convert ((h.low i).mul (Line.lap (A i))).add ((h.lead i).mul (A i * Null.const o η)) using 1
  simp only [terms,expand,advance,Line.grad,Fin.sum_univ_three]
  ring

end Stiff

end Heat.Helmholtz.Rational
