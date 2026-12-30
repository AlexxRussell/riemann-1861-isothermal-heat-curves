module

public import Heat.Flows.ShearResultantReduce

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

lemma vanish3 {x f₀ f₁ f₂ f₃ g₀ g₁ g₂ : R}
    (hf : f₀+f₁*x+f₂*x^2+f₃*x^3 = 0)
    (hg : g₀+g₁*x+g₂*x^2 = 0) :
    res3 f₀ f₁ f₂ f₃ g₀ g₁ g₂ = 0 := by
  unfold res3
  dsimp only
  apply vanish2 hg
  linear_combination g₂^2*hf-(g₂*f₃*x+(g₂*f₂-f₃*g₁))*hg

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
