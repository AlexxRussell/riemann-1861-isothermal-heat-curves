module

public import Heat.Flows.DevelopableSpin

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable (F : Plane K) (N : Derivation ℤ K K) (w : K)

def Z : Derivation ℤ K K := N+w • F.V

lemma z (x : K) : Z F N w x = N x + w*F.V x := rfl

/-- Principal frame of the tilted plane field. The basic quantities
have zero derivative in the original fibre direction Z. -/
structure Axes (U : Space K) (E : Triad K) (F : Plane K) (N : Derivation ℤ K K)
    (w b o : K) : Prop where
  metric : Metric E 1 1
  first : U.walk E.r = F.P
  second : U.walk E.d = F.L
  normal : U.walk E.t = N
  pp : act F.P E.r = F.a • E.d+(F.l*w) • E.t
  pl : act F.P E.d = (-F.a) • E.r
  pn : act F.P E.t = (-(F.l*w)) • E.r
  lp : act F.L E.r = b • E.d
  ll : act F.L E.d = (-b) • E.r
  ln : act F.L E.t = 0
  np : act N E.r = (o*w) • E.d+F.p • E.t
  nl : act N E.d = (-(o*w)) • E.r+F.q • E.t
  nn : act N E.t = (-F.p) • E.r+(-F.q) • E.d
  nz : F.l ≠ 0
  wn : w ≠ 0
  varying : Z F N w w ≠ 0
  za : Z F N w F.a = 0
  zs : Z F N w F.s = 0
  zl : Z F N w F.l = 0
  zp : Z F N w F.p = 0
  zq : Z F N w F.q = 0
  zo : Z F N w o = 0
  stableP : ∀ x, Z F N w x = 0 → Z F N w (F.P x) = 0
  stableL : ∀ x, Z F N w x = 0 → Z F N w (F.L x) = 0

end Developable
end Moving
end Heat.Flows
