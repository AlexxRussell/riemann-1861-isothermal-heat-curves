module

public import Heat.Helmholtz.InputsFull

@[expose] public section

/-! Charts along a specified line preserve all original differential identities. -/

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

structure LineChart (a : K → Batch p) (r : ℤ) (n : ℕ) where
  Space : Type
  source : Space → Ω
  chart : Chart (adapt p source r ∘ a) 0 n

namespace LineChart
variable {C : LineChart a r n}

abbrev Map (C : LineChart a r n) (o : Point) := C.chart.Map (shear (-r) o)

def out (C : LineChart a r n) (φ : C.Map o) := undo o r ∘ C.chart.output φ

lemma transferred {y : C.chart.State → ℝ} {c : Fin C.chart.count → germs 0}
    {φ : C.Map o} (h : C.chart.Solves y c φ) :
    ∃ ψ : Transfer (allD a) o, ∀ j, Send ψ (a j) (C.out φ j) := by
  let τ := h.2.2.2.transfer
  let ρ := C.source ∘ C.chart.source
  have hh (j) : Send τ (adapt p ρ r (a j)) (C.chart.output φ j) := h.sends j
  have hs : Supports (ρ:=ρ) (r:=r) (o:=o) a τ := by
    intro j
    exact (hh j).choose
  exact ⟨hs.out,fun j => hs.sends j (hh j)⟩

def Recovers (C : LineChart a r n) (x : Ω) :=
  ∃ y c, ∃ φ : C.Map (p x), C.chart.Solves y c φ ∧ C.out φ = fun j => a j x

lemma recover {x : C.Space} (hx : C.chart.Covers x) : C.Recovers (C.source x) := by
  obtain ⟨y,c,φ,hφ,he⟩ := Chart.recover hx
  refine ⟨y,c,φ,hφ,?_⟩
  rw [out,he]
  exact funext fun j => undo_adapt r (a j) C.source x

end LineChart

end Parametric

end Heat.Helmholtz.Rational
