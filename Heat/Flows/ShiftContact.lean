module

public import Heat.Flows.ShiftSequence

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Shift
open Polynomial

variable {K : Type*} [Field K] {d : Derivation ℤ K K} {P Q S : K[X]} {f g : ℕ → K}

variable [CharZero K]

omit [CharZero K] in
lemma differentiated (d : Derivation ℤ K K) (h : act P f = 0) :
    act (coeffDiff d P) f + act P (diff d f) = 0 := by
  rw [←leibniz,h,diff_zero]

lemma cancel_two {v : ℕ → K} (h : v + v = 0) : v = 0 := by
  have hh : (2 : K) • v = 0 := by rw [two_smul,h]
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

lemma first_contact (d : Derivation ℤ K K)
    (h : act (P * P) f = 0) (hd : act P (diff d f) = 0) :
    act (coeffDiff d P) (act P f) = 0 := by
  have hh := differentiated d h
  rw [coeff_mul,add,mul,mul P,mul P,commute P,hd,zero_right,add_zero] at hh
  exact cancel_two hh

lemma third_contact (d : Derivation ℤ K K)
    (h : act (P * P) f = 0) (hd : act P (diff d f) = 0) :
    act (coeffDiff d P ^ 3) f = 0 := by
  have hk := first_contact d h hd
  have hl : act (coeffDiff d P * P) f = 0 := by rw [mul,hk]
  have hh := differentiated d hl
  rw [coeff_mul,add,mul,mul (coeffDiff d P),mul (coeffDiff d P),hd,zero_right,add_zero] at hh
  have hh' := congrArg (act (coeffDiff d P)) hh
  rw [add_right,commute _ (coeffDiff d (coeffDiff d P)),hk,zero_right,zero_add,zero_right] at hh'
  rw [pow_succ',sq,mul,mul]
  exact hh'

/-- A fourth power suffices to eliminate all derivatives of the
coefficient polynomial, without extracting a single spectral root. -/
theorem fourth_contact (d e : Derivation ℤ K K)
    (h : act (P * P) f = 0) (hd : act P (diff d f) = 0) :
    act (coeffDiff d P ^ 4) (diff e f) = 0 := by
  let Q := coeffDiff d P
  have hk : act (Q ^ 3) f = 0 := third_contact d h hd
  have hh := differentiated e hk
  have he : Q * coeffDiff e (Q ^ 3) = (3 * coeffDiff e Q) * Q ^ 3 := by
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
    norm_num
    ring
  have hh' := congrArg (act Q) hh
  rw [add_right,←mul,he,mul,hk,zero_right,zero_add,zero_right,←mul,←pow_succ'] at hh'
  exact hh'

end Shift
end Heat.Flows
