module

public import Heat.Flows.EulerOriginDerivatives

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



lemma at_origin (h : Lead S x 0 m y a) : At S x 0 (x^m*y) a := by
  unfold Lead at h
  rwa [sub_zero] at h

lemma origin_E [CharZero K] (h : Lead S x 0 m y a) (H : Hyp S x) :
    Lead S x 0 m (E S y) (E S a-m*a) := by
  have hi := (H.origin_E h.at_origin).sub ((EulerRoot.Value.nat m).mul h.at_origin)
  unfold Lead
  rw [sub_zero]
  convert hi using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,H.power_E]
  ring

lemma origin_D [CharZero K] (h : Lead S x 0 m y a) (H : Hyp S x) :
    Lead S x 0 m (D S y) (D S a) := by
  have hi := H.origin_D h.at_origin
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,H.power_D,mul_zero,add_zero] at hi
  unfold Lead
  rwa [sub_zero]

end Lead

end Exceptional
end Shear
end Moving
end Heat.Flows
