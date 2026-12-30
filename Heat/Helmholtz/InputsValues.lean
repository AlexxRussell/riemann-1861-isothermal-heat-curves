module

public import Heat.Helmholtz.InputsMenu

@[expose] public section

/-! The value of every spatial first derivative follows rationally from the state and initial input values. -/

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

variable {L : Rule K n} {b : Fin n → K} {y : K → ℝ}
  {c : Fin n → germs 0} {Y Z : Aux K n → germs 0}

open Ray (Quasi DataRing Extends restrictMap readings sectionAt restriction restrict_axis
  restrict_value data data_succ)
variable {T : Aux K n → germs o}
  {φ ψ : DataRing l (auxiliary L a l b) →+* germs o}
  {w : Aux K n × ℕ → ℝ} {hL : Records L a l b}

def derivative (L : Rule K n) (y : K → ℝ) (c : Fin n → germs 0) (i : Fin 3) (j : K) :=
  (applyAt (initial y c) (L.den i j))⁻¹ * applyAt (initial y c) (L.num i j)

lemma Spatial.state (h : Spatial hL y c φ) :
    evaluate o ∘ (sectionAt φ ∘ Sum.inl) = initial y c := by
  rw [←h.lift.at_start]
  exact funext fun _ => (restrict_value _ _).symm

lemma Spatial.gradient (h : Spatial hL y c φ) (i j) :
    evaluate o (Line.grad (sectionAt φ (core j)) i) = derivative L y c i j := by
  have he := tracks (hL:=hL) h.2.2
  have ht := congrArg (evaluate o) (he.inverse i j)
  rw [map_mul,map_applyAt,h.state,map_one] at ht
  rw [he.deriv,map_mul,map_applyAt,h.state,derivative]
  exact congrArg (· * _) (eq_inv_of_mul_eq_one_right ht)

variable {r : ℤ} {C : LineChart a r n} {z : C.chart.State → ℝ}
  {v : Fin C.chart.count → germs 0} {ψ' : C.Map o}

def LineChart.gradient (C : LineChart a r n) (z : C.chart.State → ℝ)
    (v : Fin C.chart.count → germs 0) (i : Fin 3) (j : K) :=
  let d := derivative C.chart.rule z v
  let k := C.chart.old j
  if i = 0 then d 0 k - (r:ℝ) * d 1 k else d i k

lemma LineChart.at_gradient (h : C.chart.Solves z v ψ') (i j) :
    evaluate o (Line.grad (C.out ψ' j) i) = C.gradient z v i j := by
  have hs (i) : evaluate _ (Line.grad (C.chart.output ψ' j) i) =
      derivative C.chart.rule z v i (C.chart.old j) := h.2.gradient i _
  rw [out,Function.comp_apply,gradient]
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl,undo_first,undo,move_value,map_sub,map_mul,map_intCast,hs,hs]
  rw [ite_eq_right hi,undo_else _ hi,undo,move_value,hs]

end Parametric

end Heat.Helmholtz.Rational
