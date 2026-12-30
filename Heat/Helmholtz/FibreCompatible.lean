module

public import Heat.Helmholtz.FibreRates

@[expose] public section

/-! Algebraic compatibility of the initial state and arbitrary control jets implies full compatibility for the driven pencil. -/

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

lemma iterate_known (hs : ∀ j, Known (readAt p) s (d l (s j)))
    (hf : Known (readAt p) s f) (n : ℕ) : Known (readAt p) s ((d l)^[n] f) := by
  let E : Fin 3 → Batch p := Pi.single l 1
  have he (g : Batch p) : walk E g = d l g := by simp only [walk,E,single_one_dotProduct,vector]
  have ht : Tangent s E := fun j => by rw [he];exact hs j
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply',←he]
    exact ih.walk_of ht

lemma consistent [Fintype K] (hr : Records L a r l) (h : Lift L l y c Y)
    (he : Compatible (tower a r l) (Sum.elim (readings l c) y)) :
    Ray.Consistent l (auxiliary L a r l) (readings l Y) := by
  refine ⟨?_,Ray.readings_factorial _ _⟩
  rw [←old_tower a r l Y c,←test_tower (a:=a) (r:=r) h] at he
  rw [←origin_old (auxiliary L a r l) Y l,←origin_extra (auxiliary L a r l) Y l]
  apply extend he
  rintro ⟨j,n⟩
  exact iterate_known (tower_step hr h) (auxiliary_known hr h j) n

end Fibre

end Heat.Helmholtz.Rational
