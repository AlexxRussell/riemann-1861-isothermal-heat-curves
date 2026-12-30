module

public import Heat.Flows.TranslationPlaneTangent

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Plane
variable {P : Plane K}
variable (h : P.Height r)
include h

lemma Height.geometry [CharZero K] (hb : P.F r P.scale (P.G r P.scale) = 0)
    (hk : P.F r P.scale (P.lap r) = 0)
    (hv : P.F r P.scale (P.G P.scale P.scale) ≠ 0) :
    P.frame.Geometry := by
  have ht := h.nonzero hb hv
  have ha : P.frame.T P.scale = 0 :=
    (h.basic ht _).mp (by unfold F; ring)
  have h₁ : P.frame.T P.B = 0 := by
    rw [h.mix,h.basic ht,Derivation.leibniz,d_sq,ha,mul_zero,smul_zero,
      add_zero,smul_eq_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero 2 h.scale_ne)
  have h₂ : P.frame.T P.curvature = 0 := by
    rw [h.drift,h.basic ht,Derivation.leibniz,ha,smul_zero,add_zero,smul_eq_mul,
      map_add,h₁,zero_add] at hk
    exact (mul_eq_zero.mp hk).resolve_left h.scale_ne
  have h₃ : P.frame.T P.turn ≠ 0 := by
    intro he
    apply hv
    rw [h.speed,h.basic ht,Derivation.leibniz,d_sq,ha,map_add,d_sq,d_sq,h₁,he]
    simp
  exact ⟨h.scale_ne,ht,h₃,h.fixed,h.normal,h.angular,h₁,h₂,h.fixedB,
    h.fixedK,h.ZN,h.ZE,h.bracket,h.flat⟩

end Plane

end TranslationODE
end Heat.Flows
