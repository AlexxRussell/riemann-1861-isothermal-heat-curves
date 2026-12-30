module

public import Heat.Flows.ShearResultantSpecial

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

namespace Geometry.Obstruction
def gap (s z : K) := 3*(s-1)-4*z

/-- Normal derivatives multiplied by sixteen times the squared shear. -/
structure Flow (Δ : Derivation ℤ K K) (s z a w : K) : Prop where
  ds : Δ s = 4*gap s z*s*(1-s)
  dz : Δ z = -4*gap s z*(1+2*a)*z
  da : Δ a = 2*gap s z*normal s z a w
  dw : Δ w = slope s z a w

lemma numeral (Δ : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    Δ (OfNat.ofNat n : K) = 0 := Δ.map_natCast n

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
