module

public import Heat.Helmholtz.InputsRegular

@[expose] public section

/-! A chart with a finite initial state and unrestricted analytic input functions. -/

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

structure Chart (a : K → Batch p) (l : Fin 3) (n : ℕ) where
  Space : Type
  source : Space → Ω
  State : Type
  [finite : Fintype State]
  s : State → Batch (p ∘ source)
  old : K → State
  same : ∀ j, s (old j) = pull p source (a j)
  count : ℕ
  bound : count ≤ n
  b : Fin count → State
  rule : Rule State count
  records : Records rule s l b
  tests : Finset (Poly State)
  criterion : Criterion s l b tests

attribute [instance] Chart.finite

variable {C : Chart a l n}

def Chart.Covers (C : Chart a l n) (x : Ω) :=
  ∃ z, C.source z = x ∧ Free C.s l C.b (sample C.s z)

lemma principal [Fintype K] (h : Determined a l b) :
    ∃ C : Chart a l n, ∀ x, Free a l b (sample a x) → C.Covers x := by
  obtain ⟨L,hL⟩ := h.records
  obtain ⟨F,hF⟩ := criterion a l b
  exact ⟨⟨Ω,id,K,a,id,fun _ => rfl,n,le_rfl,b,L,hL,F,hF⟩,fun x hx => ⟨x,rfl,hx⟩⟩

lemma no_inputs (a : K → Batch p) (l : Fin 3) (b : Fin 0 → K) (x : Ω) :
    Free a l b (sample a x) := by
  intro w P hP
  have he : Sum.elim w (sample a x) = readAt p x ∘ tower a l b := by
    funext j
    rcases j with j|j
    · exact Fin.elim0 j.1
    rfl
  rw [he,←map_applyAt,hP,map_zero]

end Parametric

end Heat.Helmholtz.Rational
