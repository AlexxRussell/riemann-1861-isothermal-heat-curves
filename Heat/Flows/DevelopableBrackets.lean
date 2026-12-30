module

public import Heat.Flows.DevelopableAxes

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

lemma lpb (x : K) : F.L (F.P x)-F.P (F.L x) = F.a*F.P x+b*F.L x+0*N x := by
  have hi : act F.L E.r-act F.P E.d = E.lin F.a b 0 := by
    rw [H.lp,H.pl,Triad.lin]
    module
  rw [bracket U E _ _ _ _ H.second H.first hi,H.first,H.second,H.normal]

lemma lnb (x : K) : F.L (N x)-N (F.L x) = o*w*F.P x+0*F.L x+(-F.q)*N x := by
  have hi : act F.L E.t-act N E.d = E.lin (o*w) 0 (-F.q) := by
    rw [H.ln,H.nl,Triad.lin]
    module
  rw [bracket U E _ _ _ _ H.second H.normal hi,H.first,H.second,H.normal]

lemma pnb (x : K) : F.P (N x)-N (F.P x) = -(F.l*w)*F.P x+(-(o*w))*F.L x+(-F.p)*N x := by
  have hi : act F.P E.t-act N E.r = E.lin (-(F.l*w)) (-(o*w)) (-F.p) := by
    rw [H.pn,H.np,Triad.lin]
    module
  rw [bracket U E _ _ _ _ H.first H.normal hi,H.first,H.second,H.normal]

end Axes

end Developable
end Moving
end Heat.Flows
