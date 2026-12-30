module

public import Heat.Flows.EulerPoleDerivative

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

lemma two : At S x r 2 2 := .constant (d_two _) (d_two _)
lemma four : At S x r 4 4 := .constant (d_four _) (d_four _)

lemma weight (h : Lead S x r m y a) (k : n = m) : Lead S x r n y a := k.symm ▸ h

lemma normal [CharZero K] (h : Lead S x r n y b) (H : Hyp S x) (hr : Coeff S r)
    (hu : Lead S x r m (u S x) a) (hm : 0 < m) :
    Lead S x r (m+(n+1)) (N S x y) (a*(-(n : K)*r*b)) := by
  rw [split]
  have hd := (h.horizontal H hr).scale
    ((EulerRoot.Value.variable_x (τ := S.T) (δ := E S) (x := x) (r := r)).pow 4)
  simpa only [zero_add] using
    (hd.up hr (show n+1 < m+(n+1) by omega)).add (hu.mul (h.transverse H hr))

lemma incl (h : Integral S x r y) (hr : Coeff S r) (hm : 0 < m) :
    Lead S x r m y 0 := by
  obtain ⟨_,k⟩ := h
  exact (regular k).up hr hm

end Lead

end Exceptional
end Shear
end Moving
end Heat.Flows
