module

public import Heat.Helmholtz.InputsValues

@[expose] public section

/-! Transfer any polynomial test in the original state and its first derivatives to a rational initial guard. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Null (rep atPoint diff)
variable {z : Point} {A : Scalar} {r : ℤ}

variable {C : LineChart a r n} {z : C.chart.State → ℝ}
  {v : Fin C.chart.count → germs 0} {ψ : C.Map o}

abbrev FirstOrder (K : Type) := K ⊕ Ends K

def field (a : K → Batch p) := Sum.elim a (slopes a)

def evaluated (U : K → germs o) :=
  Sum.elim (evaluate o ∘ U) (fun j : Ends K => evaluate o (Line.grad (U j.2) j.1))

def LineChart.table (C : LineChart a r n) (z : C.chart.State → ℝ)
    (v : Fin C.chart.count → germs 0) : FirstOrder K → ℝ :=
  Sum.elim (z ∘ C.chart.old) fun j => C.gradient z v j.1 j.2

lemma LineChart.evaluated (h : C.chart.Solves z v ψ) :
    Parametric.evaluated (C.out ψ) = C.table z v := by
  funext j
  rcases j with j|⟨i,j⟩
  · exact LineChart.initial h j
  exact LineChart.at_gradient h i j

def Applies (a : K → Batch p) (P : Poly (FirstOrder K)) (x : Ω) :=
  applyAt (readAt p x ∘ field a) P ≠ 0

def LineChart.Passes (C : LineChart a r n) (P : Poly (FirstOrder K))
    (z : C.chart.State → ℝ) (v : Fin C.chart.count → germs 0) :=
  C.chart.Accepts z v ∧ applyAt (C.table z v) P ≠ 0

lemma LineChart.test (h : C.chart.Solves z v ψ) (P : Poly (FirstOrder K)) :
    C.Passes P z v ↔ applyAt (Parametric.evaluated (C.out ψ)) P ≠ 0 := by
  rw [Passes,LineChart.evaluated h]
  exact and_iff_right ⟨h.1,h.2.lift.ready⟩

end Parametric

end Heat.Helmholtz.Rational
