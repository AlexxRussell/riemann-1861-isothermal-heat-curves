module

public import Heat.Flows.EulerOriginMonomial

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
namespace Lead
variable {S : Frame K} {x r y z a b : K} {m n : ℕ}

lemma lower_part (h : Lead S x 0 n y 0) (k : n ≤ m) :
    Lead S x 0 m y 0 := by
  rcases k.eq_or_lt with rfl|ht
  · exact h
  · exact h.up Coeff.zero ht

lemma origin_normal [CharZero K] (h : Lead S x 0 n y b) (H : Hyp S x)
    (hu : Lead S x 0 m (u S x) a) :
    Lead S x 0 (m+n) (N S x y) (a*(E S b-n*b)) := by
  have hx : At S x 0 x 0 := .variable_x
  have hd := (h.origin_D H).scale (hx.pow 4)
  rw [zero_pow (by decide : 4 ≠ 0),zero_mul] at hd
  rw [split]
  simpa only [zero_add] using
    (hd.lower_part (Nat.le_add_left n m)).add (hu.mul (h.origin_E H))

lemma base (h : Integral S x 0 y) (m : ℕ) : ∃ a, Lead S x 0 m y a := by
  obtain ⟨_,k⟩ := h
  unfold Lead
  rw [sub_zero]
  exact ⟨_,(EulerRoot.Value.variable_x.pow m).mul k⟩

end Lead

end Exceptional
end Shear
end Moving
end Heat.Flows
