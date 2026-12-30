module

public import Heat.Flows.EulerFormPolynomial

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

/-- Fraction-free elimination in degrees two, three and four. -/
def res2 (f₀ f₁ f₂ g₀ g₁ : R) : R :=
  g₁^2*f₀-g₀*(g₁*f₁-f₂*g₀)

def res3 (f₀ f₁ f₂ f₃ g₀ g₁ g₂ : R) : R :=
  let b := g₂*f₂-f₃*g₁
  res2 g₀ g₁ g₂ (g₂^2*f₀-b*g₀) (g₂*(g₂*f₁-f₃*g₀)-b*g₁)

def res4 (f₀ f₁ f₂ f₃ f₄ g₀ g₁ g₂ g₃ : R) : R :=
  let b := g₃*f₃-f₄*g₂
  res3 g₀ g₁ g₂ g₃ (g₃^2*f₀-b*g₀) (g₃*(g₃*f₁-f₄*g₀)-b*g₁)
    (g₃*(g₃*f₂-f₄*g₁)-b*g₂)

end Geometry.Obstruction
end Exceptional
end Shear
end Moving
end Heat.Flows
