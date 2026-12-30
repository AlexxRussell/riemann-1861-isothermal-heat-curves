module

public import Heat.Helmholtz.FibreVariation

@[expose] public section

/-! Only the two tip coordinates can contribute to a derivative of a constraint. -/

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

open MvPolynomial (pderiv)
variable [Fintype J] {v : J → ℝ} {i : Fin 3} {α : Bool → ℝ}

variable {z : Bool → I} {t : Prefix K m → Batch p}

lemma tip_injective (m : ℕ) : Function.Injective (tip (K:=K) m) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

lemma tip_value (b : Bool) :
    change t x (tip m) α (MvPolynomial.X (tip m b)) = α b := by
  have ht : tip (K:=K) m false ≠ tip m true := fun he => Bool.false_ne_true (tip_injective _ he)
  cases b
  · simp only [change,MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_X_of_ne ht,map_one,
      map_zero,one_mul,zero_mul,add_zero]
  simp only [change,MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_X_of_ne (Ne.symm ht),
    map_one,map_zero,one_mul,zero_mul,zero_add]

lemma off_value {j : I} (h : ∀ b, j ≠ z b) :
    change s x z α (MvPolynomial.X j) = 0 := by
  simp only [change,MvPolynomial.pderiv_X_of_ne (h _),map_zero,zero_mul,zero_add]

lemma tip_rule (hv : Probe (readAt p) t u x v)
    (ht : ∀ b, Lead (readAt p) t u x v (d i (t (tip m b))) (α b))
    (hl : ∀ j, (∀ b, j ≠ tip m b) → Jet t 1 (t j))
    {q : Poly (Prefix K m)} (he : applyAt t q = 0) :
    change t x (tip m) α q = 0 := by
  refine forbid (tip m) (i:=i) hv ?_ he
  intro j
  by_cases hh : ∃ b, j = tip m b
  · obtain ⟨b,rfl⟩ := hh
    rw [tip_value]
    exact ht b
  rw [off_value (not_exists.mp hh)]
  exact ((hl j (not_exists.mp hh)).lower i).base.lead

end Fibre

end Heat.Helmholtz.Rational
