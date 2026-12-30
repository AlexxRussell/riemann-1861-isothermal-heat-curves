module

public import Heat.Flows.ShiftFactors

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Shift
open Polynomial

variable {K : Type*} [Field K] {d : Derivation ℤ K K} {P Q S : K[X]} {f g : ℕ → K}

variable {D : Fin 3 → Derivation ℤ K K}

variable {c : K} {m : ℕ}

lemma diff_power (d : Derivation ℤ K K) (c : K) (m : ℕ) (f : ℕ → K) :
    diff d (act ((X + C c)^(m+1)) f) =
      (((m : K)+1)*d c) • act ((X + C c)^m) f +
        act ((X + C c)^(m+1)) (diff d f) := by
  have he : coeffDiff d ((X + C c)^(m+1)) =
      C (((m : K)+1)*d c) * (X + C c)^m := by
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,map_add,dx,dc,zero_add,
      Nat.add_sub_cancel,map_mul,map_add,map_one,map_natCast,Nat.cast_add,Nat.cast_one]
    ring
  rw [leibniz,he,mul,C_apply]

lemma first_jet (d : Derivation ℤ K K) (h : act ((X + C c)^(m+1)) f = 0) :
    act ((X + C c)^(m+1)) (diff d f) = -(((m : K)+1)*d c) • act ((X + C c)^m) f := by
  have he := diff_power d c m f
  rw [h,diff_zero] at he
  rw [neg_smul,eq_neg_iff_add_eq_zero,add_comm]
  exact he.symm

lemma second_jet (d : Derivation ℤ K K) (h : act ((X + C c)^(m+1)) f = 0) :
    act ((X + C c)^(m+2)) (diff d (diff d f)) =
      (((m : K)+1)*(m+2)*(d c)^2) • act ((X + C c)^m) f := by
  let R := X + C c
  let Y := act (R^m) f
  have hy : act R Y = 0 := by
    unfold Y
    rw [←mul,←pow_succ']
    exact h
  have hh : act R (diff d Y) = -(d c) • Y := by
    have he := differentiated d hy
    unfold R at he
    rw [map_add,dx,dc,zero_add,C_apply] at he
    rw [neg_smul,eq_neg_iff_add_eq_zero,add_comm]
    exact he
  have hx := congrArg (act R) (congrArg (diff d) (first_jet d h))
  rw [diff_power,diff_smul,add_right,add_right,linear,linear,linear] at hx
  change (((m : K)+1)*d c) • act R (act (R^m) (diff d f)) +
      act R (act (R^(m+1)) (diff d (diff d f))) =
    d (-(((m : K)+1)*d c)) • act R Y + -(((m : K)+1)*d c) • act R (diff d Y) at hx
  rw [←mul R (R^m),←pow_succ',←mul R (R^(m+1)) (diff d (diff d f)),←pow_succ',
    hh,hy,smul_zero,zero_add] at hx
  unfold Y R at hx
  rw [first_jet d h,smul_smul,smul_smul] at hx
  rw [eq_sub_of_add_eq' hx,←sub_smul]
  congr 1
  ring


def anisotropic (K : Type*) [Field K] :=
  ∀ a : Fin 3 → K, a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 0 → ∀ i, a i = 0

/-- The heat equation lowers the multiplicity of a moving linear
factor. Its square norm is nonzero in a formally real coefficient field. -/
theorem lower [CharZero K] (ha : anisotropic K) (hc : caloric D f)
    (hv : ∃ i, D i c ≠ 0) (h : act ((X + C c)^(m+1)) f = 0) :
    act ((X + C c)^m) f = 0 := by
  obtain ⟨i,hi⟩ := hv
  have hn : D 0 c ^ 2 + D 1 c ^ 2 + D 2 c ^ 2 ≠ 0 := fun he =>
    hi (ha (fun j => D j c) he i)
  have hz : act ((X + C c)^(m+2)) (step K f) = 0 := by
    rw [←X_apply,commute,pow_succ' _ (m+1),mul,h,zero_right,zero_right]
  rw [←hc,add_right,add_right,second_jet _ h,second_jet _ h,second_jet _ h,
    ←add_smul,←add_smul,←mul_add,←mul_add] at hz
  have hn' : ((m : K)+1) * (m+2) ≠ 0 := by
    have he : ((m : K)+1) * (m+2) = ((↑((m+1)*(m+2)) : K)) := by norm_num
    rw [he]
    exact Nat.cast_ne_zero.mpr (by positivity)
  exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero hn' hn)

end Shift
end Heat.Flows
