module

public import Heat.Helmholtz.BasisPoly

@[expose] public section

/-! A nontrivial relation at the ultrafilter prime has a nontrivial derivative in characteristic zero. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}

variable {S : Subring (Ω → R)} {P Q : Polynomial (Ω → R)}


def atIndex (x : Ω) : (Ω → R) →+* R := Pi.evalRingHom (fun _ => R) x

lemma constant_at (P : Polynomial (Ω → R)) (f : Ω → R) (x : Ω)
    (hc : ∀ k, P.coeff (k+1) x = 0) : P.eval f x = P.coeff 0 x := by
  have he : P.map (atIndex x) = C (P.coeff 0 x) := by
    ext k
    rw [coeff_map,coeff_C]
    cases k with
    | zero => simp [atIndex]
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      exact hc k
  change atIndex x (P.eval f) = _
  rw [←eval_map_apply,he,eval_C]

def Active (U : Ultrafilter Ω) (P : Polynomial (Ω → R)) :=
  ∃ k, ¬ Vanishes U (P.coeff k)

lemma Active.nonconstant (ha : Active U P) (hz : Vanishes U (P.eval f)) :
    ∃ k, ¬ Vanishes U (P.coeff (k+1)) := by
  by_contra! he
  have hc : ∀ᶠ x in U, ∀ k, P.coeff (k+1) x = 0 := by
    have hj (k : Fin (P.natDegree+1)) := he k.val
    filter_upwards [eventually_all.mpr hj] with x hx k
    by_cases hk : k < P.natDegree+1
    · exact hx ⟨k,hk⟩
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < k+1 by omega)]
    rfl
  obtain ⟨k,hk⟩ := ha
  apply hk
  cases k with
  | zero => exact (hz.and hc).mono fun x h => (constant_at P f x h.2).symm.trans h.1
  | succ k => exact he k

lemma Active.derivative [IsDomain R] [CharZero R] (ha : Active U P)
    (hz : Vanishes U (P.eval f)) : Active U P.derivative := by
  obtain ⟨k,hk⟩ := ha.nonconstant hz
  refine ⟨k,fun h => hk ?_⟩
  filter_upwards [h] with x hx
  rw [coeff_derivative,Pi.mul_apply] at hx
  apply (mul_eq_zero.mp hx).resolve_right
  change atIndex x ((k : Ω → R) + 1) ≠ 0
  rw [map_add,map_natCast,map_one]
  exact_mod_cast Nat.succ_ne_zero k

lemma Active.pos (ha : Active U P) (hz : Vanishes U (P.eval f)) : P.natDegree ≠ 0 := by
  obtain ⟨k,hk⟩ := ha.nonconstant hz
  intro hp
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < k+1 by omega)] at hk
  exact hk (Eventually.of_forall fun _ => rfl)

end ODEBasis

end Heat.Helmholtz.Rational
