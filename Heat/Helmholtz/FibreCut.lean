module

public import Heat.Helmholtz.FibreSlots

@[expose] public section

/-! A single step in the specialization is variation of a top coordinate in a finite prefix. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

variable {P : Poly (Index K)} {w : Labels → ℤ}

variable {A : Type*} [CommRing A] {T : Index K → A} {j : Labels} {k : ℕ}

abbrev Prefix (K : Type) (m : ℕ) := K ⊕ (Fin (m+1) × Bool)

def start (m : ℕ) (T : Index K → A) : Prefix K m → A :=
  Sum.elim (T ∘ Sum.inr) (fun j => T (.inl (j.2,j.1.val)))

def tip (m : ℕ) (b : Bool) : Prefix K m := .inr (Fin.last m,b)

def shade (w : Labels → ℤ) (k : ℕ) : Index K → Poly (Prefix K (k/2)) :=
  Sum.elim (fun j => if h : serial j ≤ k then MvPolynomial.X (.inr (⟨j.2,serial_le h⟩,j.1))
    else MvPolynomial.C (w j)) (fun i => MvPolynomial.X (.inl i))

def crop (P : Poly (Index K)) (w : Labels → ℤ) (k : ℕ) : Poly (Prefix K (k/2)) :=
  applyAt (shade w k) P

lemma crop_eval (T : Index K → A) (w : Labels → ℤ) (k : ℕ) (P : Poly (Index K)) :
    applyAt (start (k/2) T) (crop P w k) = applyAt (mixed T w (k+1)) P := by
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

lemma crop_update [DecidableEq K] (T : Index K → A) (w : Labels → ℤ) (k : ℕ)
    (P : Poly (Index K)) :
    applyAt (Function.update (start (k/2) T) (tip _ (pick k).1) (w (pick k) : A))
      (crop P w k) = applyAt (mixed T w k) P := by
  rw [crop,map_applyAt]
  congr 2
  funext j
  rcases j with j|j
  · by_cases h : serial j ≤ k
    · simp only [Function.comp_apply,shade,Sum.elim_inl,dite_eq_left h,applyAt_X,mixed]
      rcases h.eq_or_lt with he|ht
      · have hj : j = pick k := by rw [←he,pick_index]
        subst j
        rw [index_pick,ite_eq_right (lt_irrefl k)]
        exact Function.update_self _ _ _
      have hn : (Sum.inr (⟨j.2,serial_le h⟩,j.1) : Prefix K (k/2)) ≠ tip _ (pick k).1 := by
        intro hz
        have hu : j = pick k := by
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

end Fibre

end Heat.Helmholtz.Rational
