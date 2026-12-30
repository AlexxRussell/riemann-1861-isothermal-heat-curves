module

public import Heat.Flows.SpeedNil

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace EulerRoot
open Speed
variable {K : Type*} [Field K] {δ : Derivation ℤ K K} {c d x y z r a b : K}

/-- Finite sums with positive integral exponents. The successive
operators commute, so each exponent can be removed independently. -/
inductive Positive (δ : Derivation ℤ K K) : K → Prop
  | zero : Positive δ 0
  | step (n : ℕ) (hn : n ≠ 0) {y : K} : Positive δ (δ y - n*y) → Positive δ y

namespace Positive

lemma shift (h : Positive δ y) (n : ℕ) : Positive δ (δ y - n*y) := by
  induction h with
  | zero => simp only [map_zero,mul_zero,sub_zero]; exact .zero
  | @step m hm y _ ih =>
    apply step m hm
    convert ih using 1
    simp only [map_sub,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast]
    ring

lemma add (h : Positive δ y) (k : Positive δ z) : Positive δ (y+z) := by
  induction h generalizing z with
  | zero => rwa [zero_add]
  | @step n hn y _ ih =>
    apply step n hn
    convert ih (k.shift n) using 1
    rw [map_add]; ring

lemma monomial (hx : δ x = x) (hc : FiniteOrder δ c) (n : ℕ) :
    Positive δ (c*x^(n+1)) := by
  induction hc with
  | zero => rw [zero_mul]; exact .zero
  | @next c _ ih =>
    apply step (n+1) (Nat.succ_ne_zero _)
    convert ih using 1
    simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
      nsmul_eq_mul,hx,Nat.add_sub_cancel]
    ring

end Positive

end EulerRoot
end Heat.Flows
