module

public import Heat.Helmholtz.StiffAdjustment

@[expose] public section

/-! A three-level vanishing condition stable under analytic coefficients. -/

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


open Recovery (High)

structure Filtered (F : germs o) (n : ℕ) : Prop where
  now : F ∈ vanish o (n+2)
  once : Line.lap F ∈ vanish o (n+1)
  twice : Line.lap (Line.lap F) ∈ vanish o n

lemma Filtered.high (h : Filtered F n) : High (vanish o 0) (n+1) F := by
  constructor
  · rw [Recovery.jet_point]
    exact h.now
  rw [Recovery.jet_point]
  exact h.once

lemma Filtered.reduced (h : Filtered F n) : High (vanish o 0) n (Line.lap F) := by
  constructor
  · rw [Recovery.jet_point]
    exact h.once
  rw [Recovery.jet_point]
  exact h.twice

lemma Filtered.from_high (h : High (vanish o 0) (n+1) F)
    (k : High (vanish o 0) n (Line.lap F)) : Filtered F n := by
  exact ⟨by rw [←Recovery.jet_point];exact h.ordinary,
    by rw [←Recovery.jet_point];exact h.trace,by rw [←Recovery.jet_point];exact k.trace⟩

lemma Filtered.mul (h : Filtered F n) (A : germs o) : Filtered (A*F) n := by
  apply Filtered.from_high (h.high.mul A)
  rw [Recovery.lap_mul]
  have he : High (vanish o 0) n F :=
    ⟨Recovery.down h.high.ordinary,Recovery.down h.high.trace⟩
  exact ((h.reduced.mul A).add (he.mul _)).add ((h.high.dot _).mul _)

lemma Filtered.minus (h : Filtered F n) (k : Filtered G n) : Filtered (F-G) n :=
  Filtered.from_high (h.high.sub k.high) (by rw [Recovery.lap_sub];exact h.reduced.sub k.reduced)

lemma Filtered.add (h : Filtered F n) (k : Filtered G n) : Filtered (F+G) n :=
  Filtered.from_high (h.high.add k.high) (by rw [Line.lap_add];exact h.reduced.add k.reduced)

end Stiff

end Heat.Helmholtz.Rational
