module

public import Heat.Flows.ExceptionalPowers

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
namespace Bound
variable {S : Frame K} {x y a r : K} {n : ℕ}

lemma quotient (h : Bound S x (n+1) y) (hr : Coeff S r) :
    ∃ b z, Coeff S b ∧ Bound S x n z ∧ y = b+(x-r)*z := by
  induction n generalizing y with
  | zero =>
    cases h with
    | more ha hy =>
      cases hy with
      | base hc => exact ⟨_,_,ha.add (hr.mul hc),.base hc,by ring⟩
  | succ n ih =>
    cases h with
    | more ha hy =>
      obtain ⟨b,z,hb,hz,he⟩ := ih hy
      exact ⟨_,_,ha.add (hr.mul hb),.more hb hz,by rw [he]; ring⟩

lemma reduce [CharZero K] (h : Bound S x (n+1) ((x-r)*y)) (H : Hyp S x)
    (hr : Coeff S r) (hy : Integral S x r y) : Bound S x n y := by
  obtain ⟨b,z,hb,hz,he⟩ := h.quotient hr
  obtain ⟨a,ha⟩ := hy
  obtain ⟨_,_,hk⟩ := hz.value hr
  have ht : At S x r (x-r) 0 := by
    simpa using (EulerRoot.Value.variable_x (x := x) (r := r)).sub hr.val
  have hi := H.at_zero ((ht.mul ha).sub (hb.val.add (ht.mul hk))) (sub_eq_zero.mpr he)
  have hn : x-r ≠ 0 := by
    intro hq
    exact H.nz (H.ex.symm.trans ((congrArg (E S) (sub_eq_zero.mp hq)).trans hr.fixed))
  have h₀ : b = 0 := by simpa using hi
  rw [h₀,zero_add] at he
  rwa [mul_left_cancel₀ hn he]

end Bound

end Exceptional
end Shear
end Moving
end Heat.Flows
