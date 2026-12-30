module

public import Heat.Flows.ExponentialCollapse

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

open TranslationODE

variable {S : Frame K} {a u c : K} [CharZero K]
namespace Law

lemma vanishing (h : Law S a u c) (hz : S.M = 0) (hl : S.L = a^2) :
    Repeated S u 0 (-2*a/u) 0 c := by
  have hu : u ≠ 0 := by
    intro hu
    apply h.norm_ne
    rw [h.norm_eq,eval,hl,hz,hu]
    ring
  refine ⟨hu,h.nz,map_zero _,?_,map_zero _,h.tc,?_,?_⟩
  · simp [Derivation.leibniz_div,Derivation.leibniz,d_two,h.base,h.slope]
  · rw [h.norm_eq,eval,hl,hz]
    field_simp
    ring
  rw [h.ratio]
  ring

end Law

end Proportion
end Shear
end Moving
end Heat.Flows
