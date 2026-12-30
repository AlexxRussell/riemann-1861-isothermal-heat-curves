module

public import Heat.Helmholtz.InputsPromote

@[expose] public section

/-! Restriction of families preserves rational expressions and axial derivatives. -/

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

def pull (p : Ω → Point) (ρ : Ω' → Ω) : Batch p →+* Batch (p ∘ ρ) where
  toFun := fun f y => f (ρ y)
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

lemma pull_data (ρ : Ω' → Ω) (l : Fin 3) (a : K → Batch p) :
    data l (pull p ρ ∘ a) = pull p ρ ∘ data l a := by
  funext ⟨j,m⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [data_succ,ih,Function.comp_apply,Function.comp_apply,data_succ]
    rfl

lemma pull_joined (ρ : Ω' → Ω) (l : Fin 3) (a : K → Batch p) (b : Fin n → K) :
    joined (pull p ρ ∘ a) l b = pull p ρ ∘ joined a l b := by
  funext j
  rcases j with j|j <;> rfl

lemma pull_known (ρ : Ω' → Ω) (h : Known (readAt p) s f) :
    Known (readAt (p ∘ ρ)) (pull p ρ ∘ s) (pull p ρ f) := by
  obtain ⟨c,e,hc,he⟩ := h
  refine ⟨c,e,?_,?_⟩
  · rw [←map_applyAt]
    exact fun y => hc (ρ y)
  rw [←map_applyAt,←map_applyAt,←map_mul,he]

lemma Determined.pullback (h : Determined a l b) (ρ : Ω' → Ω) :
    Determined (pull p ρ ∘ a) l b := by
  intro i j
  rw [pull_joined]
  exact pull_known ρ (h i j)

end Parametric

end Heat.Helmholtz.Rational
