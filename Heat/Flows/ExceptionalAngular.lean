module

public import Heat.Flows.ExceptionalRatio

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
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

omit [CharZero K] in
lemma tq : S.T (q S) = 0 := by simp [q,Moving.half,h.basic.tf]

omit [CharZero K] in
lemma te {t : K} (ht : S.T t = 0) : S.T (E S t) = 0 := by
  simp [e,Derivation.leibniz,Derivation.leibniz_div,d_two,h.basic.th,h.basic.preserveD _ ht]

omit [CharZero K] in
lemma td {t : K} (ht : S.T t = 0) : S.T (D S t) = 0 := by
  simp [d,Derivation.leibniz,h.tq,h.te ht,h.basic.preserveR _ ht]

lemma tp : S.T (p S x) = 0 := by
  simp [p,Derivation.leibniz,h.tx,h.basic.tA,η,h.te h.tq]

lemma re {t : K} (ht : S.T t = 0) :
    S.R (E S t) = E S (S.R t)-η S*E S t := by
  have he := h.brackets.rd t
  rw [ht,mul_zero,sub_eq_zero] at he
  simp only [e,Derivation.leibniz,Derivation.leibniz_div,map_neg,d_two,smul_eq_mul,h.rate,he]
  have hn := h.hh
  field_simp
  ring

lemma commute {t : K} (ht : S.T t = 0) :
    E S (D S t) = D S (E S t) := by
  rw [d,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_neg,d,h.re ht,η]
  ring

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
