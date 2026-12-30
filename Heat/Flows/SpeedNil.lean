module

public import Heat.Flows.QuotientRule

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

/-- Elements killed by sufficiently many derivatives. -/
inductive FiniteOrder (T : Derivation ℤ K K) : K → Prop
  | zero : FiniteOrder T 0
  | next {x : K} : FiniteOrder T (T x) → FiniteOrder T x

lemma FiniteOrder.const (h : T x = 0) : FiniteOrder T x :=
  .next (by rw [h]; exact .zero)

lemma FiniteOrder.derivative (h : FiniteOrder T x) : FiniteOrder T (T x) := by
  cases h with
  | zero => rw [map_zero]; exact .zero
  | next h => exact h

lemma FiniteOrder.neg (h : FiniteOrder T x) : FiniteOrder T (-x) := by
  induction h with
  | zero => rw [neg_zero]; exact .zero
  | next _ ih => apply next; rw [map_neg]; exact ih

lemma FiniteOrder.add (h : FiniteOrder T x) (k : FiniteOrder T y) :
    FiniteOrder T (x + y) := by
  induction h generalizing y with
  | zero => rwa [zero_add]
  | next _ ih => apply next; rw [map_add]; exact ih k.derivative

lemma FiniteOrder.mul (h : FiniteOrder T x) (k : FiniteOrder T y) :
    FiniteOrder T (x * y) := by
  induction h generalizing y with
  | zero => rw [zero_mul]; exact .zero
  | @next x hx ih =>
    induction k with
    | zero => rw [mul_zero]; exact .zero
    | @next y hy ih' =>
      apply next
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
      exact ih'.add (ih (.next hy))

end Speed
end Heat.Flows
