module

public import Heat.Flows.ShearResultantCubic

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

lemma vanish4 {x f₀ f₁ f₂ f₃ f₄ g₀ g₁ g₂ g₃ : R}
    (hf : f₀+f₁*x+f₂*x^2+f₃*x^3+f₄*x^4 = 0)
    (hg : g₀+g₁*x+g₂*x^2+g₃*x^3 = 0) :
    res4 f₀ f₁ f₂ f₃ f₄ g₀ g₁ g₂ g₃ = 0 := by
  unfold res4
  dsimp only
  apply vanish3 hg
  linear_combination g₃^2*hf-(g₃*f₄*x+(g₃*f₃-f₄*g₂))*hg

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
