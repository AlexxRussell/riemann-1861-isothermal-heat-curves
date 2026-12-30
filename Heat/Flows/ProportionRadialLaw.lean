module

public import Heat.Flows.ProportionData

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

lemma Law.coefficients {x y : K} (hx : S.T x = 0) (hy : S.T y = 0)
    (he : x+param S*y = 0) : x = 0 ∧ y = 0 := by
  have h₁ := h.compare hx hy (map_zero S.T) (by simpa only [mul_zero,add_zero] using he)
  exact ⟨h₁.1,h₁.2.1⟩

lemma Law.radial :
    S.R a = (S.f-S.A-S.B*c+2*a)*a-2*S.L ∧
    S.R u = (S.f-2*S.A-S.B*c+2*a)*u := by
  have e := h.basic
  have he := h.rx_raw
  rw [h.value,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rparam,h.value] at he
  suffices S.R a-((S.f-S.A-S.B*c+2*a)*a-2*S.L) = 0 ∧
      S.R u-(S.f-2*S.A-S.B*c+2*a)*u = 0 from
    ⟨sub_eq_zero.mp this.1,sub_eq_zero.mp this.2⟩
  apply h.coefficients
  · simp [Derivation.leibniz,d_two,h.tc,e.tf,e.tA,e.tB,e.tL,h.base,e.preserveR _ h.base]
  · simp [Derivation.leibniz,d_two,h.tc,e.tf,e.tA,e.tB,h.base,h.slope,e.preserveR _ h.slope]
  linear_combination he

end Proportion
end Shear
end Moving
end Heat.Flows
