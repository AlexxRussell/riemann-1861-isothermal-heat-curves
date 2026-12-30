module

public import Heat.Flows.DoubleFactor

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


open Nonzero
variable [CharZero K] {S : Frame K} {a u c : K}

theorem double_root (h : Law S a u c) (hu : u ≠ 0) (hd : disc a S.L (6*S.M*u) = 0) :
    ∃ A B, Repeated S u A B A c := by
  let r := root (firstCoeff a S.L) (lastCoeff a S.L (6*S.M*u))
  have ht : S.T r = 0 := troot h
  obtain ⟨hq,hk⟩ := root_eq (Q := firstCoeff a S.L) (W := lastCoeff a S.L (6*S.M*u)) hd
  have ha : S.T ((r-2*a/3)/u) = 0 := by
    simp [Derivation.leibniz_div,Derivation.leibniz,ht,h.slope,h.base,d_two,d_three]
  refine ⟨(r-2*a/3)/u,(-2*r-2*a/3)/u,hu,h.nz,ha,?_,ha,h.tc,
    factor h hu hq hk,?_⟩
  · simp [Derivation.leibniz_div,Derivation.leibniz,ht,h.slope,h.base,d_two,d_three]
  rw [h.ratio]
  ring

end Proportion
end Shear
end Moving
end Heat.Flows
