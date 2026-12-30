module

public import Heat.Flows.TranslationPlaneRotate

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed

variable {K : Type*} [Field K] [CharZero K]
variable {r a b f g : K}

namespace Plane
variable {P : Plane K}
variable (h : P.Regular)
include h

lemma Regular.flat :
    P.N P.curvature = P.E P.turn - P.turn^2 - P.curvature^2 := by
  have hn := h.bracket P.n
  have hm := h.bracket P.m
  simp only [h.Nn,h.Nm,h.En,h.Em,map_neg,Derivation.leibniz,smul_eq_mul] at hn hm
  linear_combination -P.m*hn + P.n*hm -
    (P.N P.curvature-P.E P.turn+P.turn^2+P.curvature^2)*h.unit

lemma Regular.laplacian (f : K) :
    P.frame.lap f = P.X (P.X f) + P.Y (P.Y f) + P.Z (P.Z f) := by
  change P.Z (P.Z f) + P.N (P.N f) + P.E (P.E f) +
    P.curvature * P.N f - P.turn * P.E f = _
  rw [P.normal f,P.angular f,map_add P.N,map_sub P.E,Derivation.leibniz,Derivation.leibniz,
    Derivation.leibniz,Derivation.leibniz,h.Nn,h.Nm,h.En,h.Em]
  simp only [P.angular,P.normal,smul_eq_mul]
  linear_combination (P.X (P.X f)+P.Y (P.Y f))*h.unit

end Plane

end TranslationODE
end Heat.Flows
