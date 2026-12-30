module

public import Heat.Flows.ProportionTrace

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


namespace Proportion
variable {S : Frame K} {a u c : K}

variable [CharZero K] (h : Law S a u c)
include h

omit [CharZero K] in
lemma Law.da_basic : S.T (da S) = 0 := by
  have e := h.basic
  simp [da,Derivation.leibniz,e.preserveD _ e.tA,e.th,e.tA]

lemma Law.laurent {x y z : K} (hx : S.T x = 0) (hy : S.T y = 0) (hz : S.T z = 0)
    (he : x*S.z+y+z*param S = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  apply h.compare hx hy hz
  linear_combination param S*he-x*h.zt

lemma Law.dcoeff :
    S.D S.M = 2*(S.h-m S-S.Q)*S.M ∧
    S.D S.L = 2*(S.h-2*m S)*S.L-3*S.P*S.M+a*da S ∧
    2*S.P*S.L-4*c*a*S.L+4*c*u*S.M-u*da S = 0 := by
  have e := h.basic
  have h3 : S.T 3 = 0 := by simpa using S.T.map_natCast 3
  obtain ⟨p,q,r⟩ := h.laurent (he := h.dshape)
    (by simp [Derivation.leibniz,d_two,e.th,h.tm,e.tQ,e.tM,e.preserveD _ e.tM])
    (by simp [Derivation.leibniz,d_two,h3,e.preserveD _ e.tL,e.tL,e.th,h.tm,e.tP,e.tM,h.base,
      h.da_basic])
    (by simp [Derivation.leibniz,d_two,d_four,e.tP,e.tL,e.tM,h.tc,h.slope,h.base,h.da_basic])
  exact ⟨sub_eq_zero.mp p,by linear_combination q,r⟩

end Proportion
end Shear
end Moving
end Heat.Flows
