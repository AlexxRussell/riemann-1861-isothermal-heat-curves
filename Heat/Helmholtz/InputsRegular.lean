module

public import Heat.Helmholtz.InputsIndex

@[expose] public section

/-! Restrict to the family where a chosen simple identity is regular at the center. -/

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

variable {e : Test K n} {Z : Finset (Poly (K × ℕ))}

def Clean (a : K → Batch p) (l : Fin 3) (Z : Finset (Poly (K × ℕ))) (x : Ω) :=
  ∀ q ∈ Z, readAt p x (applyAt (data l a) q) = 0 →
    pointAt p x (applyAt (data l a) q) = 0

def gate (b : Fin n → K) (e : Test K n) :=
  indexPoly (position b e.order) e.slope

def Regular (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (e : Test K n) (x : Ω) :=
  pointAt p x (applyAt (extent a l b e.order) e.poly) = 0 ∧
    readAt p x (applyAt (extent a l b e.order) e.slope) ≠ 0

lemma regular (h : Simple (pointAt p x ∘ tower a l b) e)
    (hc : Clean a l Z x) (hz : gate b e ∈ Z) : Regular a l b e x := by
  have he : start e.order (pointAt p x ∘ tower a l b) =
      pointAt p x ∘ extent a l b e.order := by
    funext j
    rcases j with j|j <;> rfl
  rw [Simple,he,←map_applyAt,←map_applyAt] at h
  have hg := hc _ hz
  rw [gate,indexPoly_eval,←extent_data] at hg
  exact ⟨h.1,fun hh => h.2 (hg hh)⟩

abbrev Family (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (e : Test K n) :=
  {x : Ω // Regular a l b e x}

def reduced (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (e : Test K n) :=
  pull p (@Subtype.val Ω (Regular a l b e)) ∘ a

lemma active (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (e : Test K n) :
    Active e (reduced a l b e) l b := by
  rw [Active,reduced,pull_extent,←map_applyAt,←map_applyAt]
  exact ⟨funext fun z => z.property.1,fun z => z.property.2⟩

end Parametric

end Heat.Helmholtz.Rational
