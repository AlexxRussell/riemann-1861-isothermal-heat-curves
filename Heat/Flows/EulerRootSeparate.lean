module

public import Heat.Flows.EulerRootPositive

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace EulerRoot
open Speed
variable {K : Type*} [Field K] {δ : Derivation ℤ K K} {c d x y z r a b : K}

namespace Positive

variable [CharZero K]

lemma invert (h : FiniteOrder δ y) (n : ℕ) (hn : n ≠ 0)
    (he : δ y - n*y = 0) : y = 0 := by
  induction h with
  | zero => rfl
  | @next y _ ih =>
    have hi := congrArg δ he
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      Derivation.map_natCast,mul_zero,add_zero,map_zero] at hi
    rw [ih hi,zero_sub,neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn)

lemma separate (h : Positive δ y) (k : FiniteOrder δ y) : y = 0 := by
  induction h with
  | zero => rfl
  | @step n hn y _ ih =>
    apply invert k n hn
    apply ih
    rw [sub_eq_add_neg]
    exact k.derivative.add (((FiniteOrder.const (δ.map_natCast n)).mul k).neg)

end Positive

end EulerRoot
end Heat.Flows
