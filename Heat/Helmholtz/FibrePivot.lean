module

public import Heat.Helmholtz.FibreShift

@[expose] public section

/-! A single-coordinate specialization with nonzero value produces a polynomial vanishing simply in that coordinate. -/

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

open Polynomial
open MvPolynomial (pderiv)
variable {A : Type*} [CommRing A] [DecidableEq I] {v : I} {Q : Poly I} {T : I → A}

variable [IsDomain A] [CharZero A]

lemma shifted_change (h : applyAt T Q = 0) {z : A}
    (hz : applyAt (Function.update T v z) Q ≠ 0) :
    ∃ n < (shift v Q).natDegree, applyAt T ((shift v Q).coeff n) = 0 ∧
      applyAt T (pderiv v ((shift v Q).coeff n)) ≠ 0 := by
  classical
  have hq : (shift v Q).map (applyAt T) ≠ 0 := by
    intro he
    have hh := shift_eval v Q T (z - T v)
    rw [add_sub_cancel,he,eval_zero] at hh
    exact hz hh.symm
  have hn : ∃ j, applyAt T ((shift v Q).coeff j) ≠ 0 := by
    by_contra! hf
    apply hq
    ext j
    rw [coeff_map,hf,coeff_zero]
  have hp := Nat.find_spec hn
  have hm : Nat.find hn ≠ 0 := fun hh => hp (by rw [hh,shift_base,h])
  have hh : Nat.find hn ≤ (shift v Q).natDegree := by
    by_contra! hs
    exact hp (by rw [coeff_eq_zero_of_natDegree_lt hs,map_zero])
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [he] at hp hh
  refine ⟨n,hh,not_not.mp (Nat.find_min hn (show n < Nat.find hn by omega)),?_⟩
  rw [shift_derivative,map_mul,map_add,map_natCast,map_one]
  exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hp

end Fibre

end Heat.Helmholtz.Rational
