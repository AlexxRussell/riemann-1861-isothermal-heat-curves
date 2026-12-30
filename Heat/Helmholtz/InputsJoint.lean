module

public import Heat.Helmholtz.InputsTrace

@[expose] public section

/-! Combine one trial curve with the actual family before testing rational formulas. -/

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
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

variable {L : Rule K n} {b : Fin n → K} {y : K → ℝ}
  {c : Fin n → germs 0} {Y Z : Aux K n → germs 0}

open Ray (Quasi DataRing Extends restrictMap readings sectionAt restriction restrict_axis
  restrict_value data data_succ)
variable {T : Aux K n → germs o}
  {φ ψ : DataRing l (auxiliary L a l b) →+* germs o}
  {w : Aux K n × ℕ → ℝ} {hL : Records L a l b}

open Fibre (base old trial extra join origin_old origin_extra)
open Ray (keep_known)

abbrev Index (K : Type) (n : ℕ) := (Fin n × ℕ) ⊕ K

def tower (a : K → Batch p) (l : Fin 3) (b : Fin n → K) : Index K n → Batch p :=
  Sum.elim (data l (inputs a l b)) a

def combined (a : K → Batch p) (l : Fin 3) (b : Fin n → K)
    (Y : Aux K n → germs 0) (c : Fin n → germs 0) : Index K n → Batch (base p) :=
  Sum.elim (data l (join (inputs a l b) c)) (join a (Y ∘ core))

lemma combined_old (a : K → Batch p) (l : Fin 3) (b : Fin n → K)
    (Y : Aux K n → germs 0) (c : Fin n → germs 0) :
    old p ∘ combined a l b Y c = tower a l b := by
  funext j
  cases j with
  | inl j => exact congrFun (origin_old _ c l) j
  | inr k => rfl

lemma combined_trial (h : Lift L l y c Y) :
    extra p ∘ combined a l b Y c = Sum.elim (readings l c) y := by
  funext j
  cases j with
  | inl j => exact congrFun (origin_extra _ c l) j
  | inr k => exact h.start k

def together (L : Rule K n) (a : K → Batch p) (l : Fin 3) (b : Fin n → K)
    (Y : Aux K n → germs 0) := join (auxiliary L a l b) Y

lemma slab (h : Lift L l y c Y) (j : Base K n) :
    Known (readAt (base p)) (combined a l b Y c) (together L a l b Y (.inl j)) := by
  rcases j with k|k
  · exact Known.coord (s:=combined a l b Y c) (.inr k)
  have he : together L a l b Y (control K k) = join (inputs a l b) c k := by
    refine Fibre.ext ?_ ?_
    · rfl
    exact h.reads k
  rw [show Sum.inl (Sum.inr k) = control K k from rfl,he]
  exact Known.coord (s:=combined a l b Y c) (.inl (k,0))

lemma counted (h : Lift L l y c Y) (q : Poly (Base K n)) :
    Known (readAt (base p)) (combined a l b Y c)
      (applyAt (together L a l b Y ∘ Sum.inl) q) :=
  keep_known (s:=together L a l b Y ∘ Sum.inl) (slab h) (.poly q)

end Parametric

end Heat.Helmholtz.Rational
