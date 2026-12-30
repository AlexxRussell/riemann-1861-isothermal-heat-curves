module

public import Heat.Flows.TranslationPlaneCurvature

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Plane
variable (P : Plane K)

def G (f g : K) := P.X f*P.X g + P.Y f*P.Y g + P.Z f*P.Z g
def F (r a f : K) := (P.Y r*P.Z a-P.Z r*P.Y a)*P.X f +
  (P.Z r*P.X a-P.X r*P.Z a)*P.Y f + (P.X r*P.Y a-P.Y r*P.X a)*P.Z f
def lap (f : K) := P.X (P.X f)+P.Y (P.Y f)+P.Z (P.Z f)

structure Height (r : K) : Prop extends P.Regular where
  x : P.X r = P.scale*P.n
  y : P.Y r = P.scale*P.m
  z : P.Z r = 1

variable {P}
variable (h : P.Height r)
include h

lemma Height.mix : P.G r P.scale = P.scale^2*P.B := by
  rw [G,h.x,h.y,h.z,h.fixed]
  have h₀ := h.normal
  rw [P.normal] at h₀
  linear_combination P.scale*h₀

lemma Height.drift : P.lap r = P.scale*(P.B+P.curvature) := by
  rw [lap,h.x,h.y,h.z,Derivation.leibniz,Derivation.leibniz,P.Z.map_one_eq_zero,curvature]
  simp only [smul_eq_mul]
  have h₀ := h.normal
  rw [P.normal] at h₀
  linear_combination h₀

omit h in
lemma Regular.inner (h : P.Regular) (f g : K) :
    P.G f g = P.N f*P.N g+P.E f*P.E g+P.Z f*P.Z g := by
  simp only [G,P.normal,P.angular]
  linear_combination -(P.X f*P.X g + P.Y f*P.Y g)*h.unit

omit h in
lemma Regular.speed (h : P.Regular) :
    P.G P.scale P.scale = P.scale^2*(P.B^2+P.turn^2) := by
  rw [h.inner,h.normal,h.angular,h.fixed]
  ring

end Plane

end TranslationODE
end Heat.Flows
