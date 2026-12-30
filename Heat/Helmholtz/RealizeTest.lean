module

public import Heat.Helmholtz.RealizeFraction

@[expose] public section

/-! A finite semialgebraic starting set and a rational system in exactly 87 variables. The reconstruction includes both the Gram chart and the third mode. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

def Admissible (L : System87) (Q : Finset (Poly Index)) (y : Index → ℝ) :=
  Regular y ∧ Domain L y ∧ ∀ q ∈ Q, applyAt y q = 0

theorem finite_charts (k : ChartType) (l : Fin 4) :
    ∃ L : System87, ∃ Q : Finset (Poly Index),
      (∀ R : Record k, Test R.cover.model l → Admissible L Q (values R)) ∧
      ∀ o y, Admissible L Q y ↔
        ∃! t : Index → germs o, Solution L o y t ∧ Preserves L (atlas k l) t ∧ Genuine k y o t := by
  obtain ⟨L,P,hm,h⟩ := charts k l
  obtain ⟨Q,hQ⟩ := clear L P
  have hd (y) (hy : Regular y ∧ ∀ q ∈ P, applyAt (extend L y) q = 0) : Domain L y := by
    obtain ⟨t,⟨ht,_⟩,_⟩ := (h 0 y).mp hy
    exact ht.domain
  have he (y) : Admissible L Q y ↔ Regular y ∧ ∀ q ∈ P, applyAt (extend L y) q = 0 := by
    constructor
    · rintro ⟨hr,h₁,h₂⟩
      exact ⟨hr,(hQ y h₁).mpr h₂⟩
    intro hy
    exact ⟨hy.1,hd _ hy,(hQ y (hd _ hy)).mp hy.2⟩
  exact ⟨L,Q,fun R hr => (he _).mpr (hm R hr),fun o y => (he y).trans (h o y)⟩

end Realize

end Heat.Helmholtz.Rational
