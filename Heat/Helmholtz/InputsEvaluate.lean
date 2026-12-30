module

public import Heat.Helmholtz.InputsFree

@[expose] public section

/-! Integer specializations of the input sequences test all real substitutions. -/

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

variable {P : Poly (Index K n)} {u : (Fin n × ℕ) → ℤ}

def specialize (w : (Fin n × ℕ) → ℤ) : Poly (Index K n) →+* Poly K :=
  applyAt (Sum.elim (fun j => MvPolynomial.C (w j)) MvPolynomial.X)

lemma specialize_eval {A : Type*} [CommRing A] (a : K → A) (w : (Fin n × ℕ) → ℤ)
    (P : Poly (Index K n)) :
    applyAt a (specialize w P) = applyAt (Sum.elim (fun j => (w j : A)) a) P := by
  rw [specialize,map_applyAt]
  congr 2
  funext j
  rcases j with j|j
  · exact applyAt_C _ _
  exact applyAt_X _ _

lemma in_variables (y : K → ℝ) (P : Poly (Index K n)) :
    ∃ Q : MvPolynomial (Fin n × ℕ) ℝ, ∀ u : (Fin n × ℕ) → ℝ,
      MvPolynomial.eval u Q = applyAt (Sum.elim u y) P := by
  let s : Index K n → MvPolynomial (Fin n × ℕ) ℝ :=
    Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j))
  refine ⟨applyAt s P,fun u => ?_⟩
  rw [map_applyAt]
  congr 2
  funext j
  rcases j with j|j
  · exact MvPolynomial.eval_X _
  exact MvPolynomial.eval_C _

lemma all_values (h : ∀ w : (Fin n × ℕ) → ℤ, applyAt y (specialize w P) = 0) :
    ∀ u : (Fin n × ℕ) → ℝ, applyAt (Sum.elim u y) P = 0 := by
  obtain ⟨Q,hQ⟩ := in_variables y P
  have hi : Set.Infinite (Set.range (fun z : ℤ => (z : ℝ))) :=
    Set.infinite_range_of_injective Int.cast_injective
  have he : Q = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun z : ℤ => (z : ℝ))) (fun _ => hi)
    intro u hu
    have hh (j : (Fin n × ℕ)) : ∃ z : ℤ, (z : ℝ) = u j := hu j (Set.mem_univ _)
    choose w hw using hh
    rw [hQ,map_zero,←funext hw,←specialize_eval]
    exact h w
  intro u
  rw [←hQ,he,map_zero]

end Parametric

end Heat.Helmholtz.Rational
