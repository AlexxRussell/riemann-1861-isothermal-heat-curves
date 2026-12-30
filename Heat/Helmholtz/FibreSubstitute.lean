module

public import Heat.Helmholtz.FibrePair
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-! Integer control sequences suffice to test polynomial identities at any real initial state. -/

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

abbrev Labels := Bool × ℕ
variable {P : Poly (Index K)} {w : Labels → ℤ}

def specialize (w : Labels → ℤ) : Poly (Index K) →+* Poly K :=
  applyAt (Sum.elim (fun j => MvPolynomial.C (w j)) MvPolynomial.X)

lemma specialize_eval {A : Type*} [CommRing A] (a : K → A) (w : Labels → ℤ)
    (P : Poly (Index K)) :
    applyAt a (specialize w P) = applyAt (Sum.elim (fun j => (w j : A)) a) P := by
  rw [specialize,map_applyAt]
  congr 2
  funext j
  rcases j with j|j
  · exact applyAt_C _ _
  exact applyAt_X _ _

lemma in_variables (y : K → ℝ) (P : Poly (Index K)) :
    ∃ Q : MvPolynomial Labels ℝ, ∀ u : Labels → ℝ,
      MvPolynomial.eval u Q = applyAt (Sum.elim u y) P := by
  let s : Index K → MvPolynomial Labels ℝ :=
    Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j))
  refine ⟨applyAt s P,fun u => ?_⟩
  rw [map_applyAt]
  congr 2
  funext j
  rcases j with j|j
  · exact MvPolynomial.eval_X _
  exact MvPolynomial.eval_C _

lemma all_values (h : ∀ w : Labels → ℤ, applyAt y (specialize w P) = 0) :
    ∀ u : Labels → ℝ, applyAt (Sum.elim u y) P = 0 := by
  obtain ⟨Q,hQ⟩ := in_variables y P
  have hi : Set.Infinite (Set.range (fun z : ℤ => (z : ℝ))) :=
    Set.infinite_range_of_injective Int.cast_injective
  have he : Q = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun z : ℤ => (z : ℝ))) (fun _ => hi)
    intro u hu
    have hh (j : Labels) : ∃ z : ℤ, (z : ℝ) = u j := hu j (Set.mem_univ _)
    choose w hw using hh
    rw [hQ,map_zero,←funext hw,←specialize_eval]
    exact h w
  intro u
  rw [←hQ,he,map_zero]

end Fibre

end Heat.Helmholtz.Rational
