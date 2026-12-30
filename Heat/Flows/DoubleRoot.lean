module

public import Heat.Flows.DoubleCubic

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
variable {S : Frame K} {a u c n v r : K} [CharZero K]

omit [CharZero K] in
lemma troot (h : Law S a u c) :
    S.T (root (firstCoeff a S.L) (lastCoeff a S.L (6*S.M*u))) = 0 := by
  have hn (k : ℕ) [k.AtLeastTwo] : S.T (OfNat.ofNat k : K) = 0 := S.T.map_natCast k
  simp [root,firstCoeff,lastCoeff,Derivation.leibniz_div,Derivation.leibniz,hn,h.base,
    h.slope,h.basic.tM,h.basic.tL]

end Proportion
end Shear
end Moving
end Heat.Flows
