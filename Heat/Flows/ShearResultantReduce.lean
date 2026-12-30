module

public import Heat.Flows.ShearResultantScalar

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
variable {R : Type*} [CommRing R]

lemma vanish2 {x f₀ f₁ f₂ g₀ g₁ : R}
    (hf : f₀+f₁*x+f₂*x^2 = 0)
    (hg : g₀+g₁*x = 0) :
    res2 f₀ f₁ f₂ g₀ g₁ = 0 := by
  unfold res2
  linear_combination g₁^2*hf-(g₁*f₂*x+(g₁*f₁-f₂*g₀))*hg

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
