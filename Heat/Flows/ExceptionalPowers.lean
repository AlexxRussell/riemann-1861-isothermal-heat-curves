module

public import Heat.Flows.ExceptionalLocalRing

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Exceptional
/-- Polynomial dependence of degree at most n with fixed coefficients. -/
inductive Bound (S : Frame K) (x : K) : ℕ → K → Prop
  | base {a} (ha : Coeff S a) : Bound S x 0 a
  | more {n a y} (ha : Coeff S a) (hy : Bound S x n y) :
      Bound S x (n+1) (a+x*y)

namespace Bound
variable {S : Frame K} {x y a r : K} {n : ℕ}

lemma scale (h : Bound S x n y) (ha : Coeff S a) : Bound S x n (a*y) := by
  induction h with
  | base hb => exact .base (ha.mul hb)
  | more hb _ ih => convert more (ha.mul hb) ih using 1; ring

lemma plus (h : Bound S x n y) (ha : Coeff S a) : Bound S x n (a+y) := by
  cases h with
  | base hb => exact .base (ha.add hb)
  | more hb hy => rw [← add_assoc]; exact more (ha.add hb) hy

lemma const (ha : Coeff S a) (n : ℕ) : Bound S x n a := by
  induction n with
  | zero => exact .base ha
  | succ n ih =>
    simpa using more ha (ih.scale Coeff.zero)

lemma value (h : Bound S x n y) (hr : Coeff S r) : ∃ b, Coeff S b ∧ At S x r y b := by
  induction h with
  | base ha => exact ⟨_,ha,ha.val⟩
  | more ha _ ih =>
    obtain ⟨_,hb,he⟩ := ih
    exact ⟨_,ha.add (hr.mul hb),.cons ha.basic (.const ha.fixed) he⟩

end Bound

end Exceptional
end Shear
end Moving
end Heat.Flows
