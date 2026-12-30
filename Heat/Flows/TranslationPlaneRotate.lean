module

public import Heat.Flows.TranslationPlaneDerivative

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

lemma Regular.Nn : P.N P.n = -P.m*P.turn := by
  rw [← h.curl,P.normal]
  linear_combination h.constant P.X

lemma Regular.Nm : P.N P.m = P.n*P.turn := by
  rw [← h.curl,P.normal]
  linear_combination h.constant P.Y

lemma Regular.En : P.E P.n = -P.m*P.curvature := by
  rw [P.angular,curvature]
  linear_combination h.constant P.Y

lemma Regular.Em : P.E P.m = P.n*P.curvature := by
  rw [P.angular,curvature]
  linear_combination -h.constant P.X

lemma Regular.bracket (f : K) :
    P.N (P.E f) - P.E (P.N f) = -P.turn*P.N f - P.curvature*P.E f := by
  rw [P.angular f,P.normal f,map_sub,map_add,Derivation.leibniz,Derivation.leibniz,
    Derivation.leibniz,Derivation.leibniz,h.Nn,h.Nm,h.En,h.Em]
  simp only [P.angular,P.normal,h.xy,smul_eq_mul]
  ring

end Plane

end TranslationODE
end Heat.Flows
