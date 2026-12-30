module

public import Heat.Helmholtz.InputsOrder

@[expose] public section

/-! Turn a one-slot specialization into a polynomial on a finite prefix. -/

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

open MvPolynomial (pderiv)
variable {A : Type} [CommRing A] [NeZero n] {b : Fin n → K}
  {P : Poly (Index K n)} {T : Index K n → A} {j : Fin n × ℕ} {u : (Fin n × ℕ) → ℤ}

abbrev Prefix (K : Type) (n m : ℕ) := K ⊕ (Fin (m+1) × Fin n)

def start (m : ℕ) (T : Index K n → A) : Prefix K n m → A :=
  Sum.elim (T ∘ Sum.inr) (fun j => T (.inl (j.2,j.1.val)))

def tip (m : ℕ) (b : Fin n) : Prefix K n m := .inr (Fin.last m,b)

def shade (w : (Fin n × ℕ) → ℤ) (k : ℕ) : Index K n → Poly (Prefix K n (k/n)) :=
  Sum.elim (fun j => if h : serial j ≤ k then MvPolynomial.X (.inr (⟨j.2,serial_le h⟩,j.1))
    else MvPolynomial.C (w j)) (fun i => MvPolynomial.X (.inl i))

def crop (P : Poly (Index K n)) (w : (Fin n × ℕ) → ℤ) (k : ℕ) : Poly (Prefix K n (k/n)) :=
  applyAt (shade w k) P

lemma crop_eval (T : Index K n → A) (w : (Fin n × ℕ) → ℤ) (k : ℕ) (P : Poly (Index K n)) :
    applyAt (start (k/n) T) (crop P w k) = applyAt (mixed T w (k+1)) P := by
  rw [crop,map_applyAt]
  congr 2
  funext j
  rcases j with j|j
  · by_cases h : serial j ≤ k
    · simp only [Function.comp_apply,shade,Sum.elim_inl,dite_eq_left h,applyAt_X,mixed,
        ite_eq_left (Nat.lt_succ_of_le h)]
      rfl
    simp only [Function.comp_apply,shade,Sum.elim_inl,dite_eq_right h,applyAt_C,mixed,
      ite_eq_right (show ¬ serial j < k+1 from by omega)]
  exact applyAt_X _ _

lemma crop_update [DecidableEq K] (T : Index K n → A) (w : (Fin n × ℕ) → ℤ) (k : ℕ)
    (P : Poly (Index K n)) :
    applyAt (Function.update (start (k/n) T) (tip _ (pick n k).1) (w (pick n k) : A))
      (crop P w k) = applyAt (mixed T w k) P := by
  rw [crop,map_applyAt]
  congr 2
  funext j
  rcases j with j|j
  · by_cases h : serial j ≤ k
    · simp only [Function.comp_apply,shade,Sum.elim_inl,dite_eq_left h,applyAt_X,mixed]
      rcases h.eq_or_lt with he|ht
      · have hj : j = pick n k := by rw [←he,pick_index]
        subst j
        rw [index_pick,ite_eq_right (lt_irrefl k)]
        exact Function.update_self _ _ _
      have hn : (Sum.inr (⟨j.2,serial_le h⟩,j.1) : Prefix K n (k/n)) ≠ tip _ (pick n k).1 := by
        intro hz
        have hu : j = pick n k := by
          have hw := Sum.inr.inj hz
          exact Prod.ext (congrArg Prod.snd hw)
            (congrArg (fun a => a.1.val) hw)
        rw [hu,index_pick] at ht
        omega
      rw [Function.update_of_ne hn,ite_eq_left ht]
      rfl
    simp only [Function.comp_apply,shade,Sum.elim_inl,dite_eq_right h,applyAt_C,mixed,
      ite_eq_right (show ¬ serial j < k from by omega)]
  rw [Function.comp_apply,shade,Sum.elim_inr,applyAt_X,Function.update_of_ne]
  · rfl
  exact Sum.inl_ne_inr

end Parametric

end Heat.Helmholtz.Rational
