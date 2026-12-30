module

public import Heat.Flows.TranslationPlaneHeight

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

lemma Height.tangent (f : K) :
    P.F r P.scale f = -(P.scale * P.turn) * P.N f +
      P.scale*P.B*P.E f + P.scale^2*P.turn*P.Z f := by
  rw [F,h.fixed,h.x,h.y,h.z,show P.scale^2*P.turn = P.scale*(P.scale*P.turn) by ring,
    ← h.angular,← h.normal]
  simp only [P.normal,P.angular]
  linear_combination (P.Y P.scale*P.X f-P.X P.scale*P.Y f)*h.unit

lemma Height.nonzero (hb : P.F r P.scale (P.G r P.scale) = 0)
    (hv : P.F r P.scale (P.G P.scale P.scale) ≠ 0) :
    P.turn ≠ 0 := by
  intro hz
  apply hv
  rw [h.mix,h.tangent] at hb
  rw [h.speed,h.tangent,hz]
  rw [hz,Derivation.leibniz P.E,d_sq,h.angular,hz] at hb
  have hk : P.E P.B = 0 ∨ P.B = 0 := by
    by_cases h₀ : P.B = 0
    · exact Or.inr h₀
    left
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h.scale_ne h₀) (pow_ne_zero 2 h.scale_ne))
    simp only [smul_eq_mul] at hb
    linear_combination hb
  simp only [Derivation.leibniz,map_add,d_sq,h.angular,hz,smul_eq_mul]
  rcases hk with he|he <;> rw [he] <;> ring

lemma Height.basic (ht : P.turn ≠ 0) (f : K) :
    P.F r P.scale f = 0 ↔ P.frame.T f = 0 := by
  have hh : P.F r P.scale f = -(P.scale*P.turn)*P.frame.T f := by
    rw [h.tangent,Frame.T_apply,Frame.D_apply]
    change _ = -(P.scale*P.turn)*(P.N f-P.scale*P.Z f-P.B*(P.turn⁻¹*P.E f))
    field_simp
    ring
  rw [hh,mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (mul_ne_zero h.scale_ne ht))

end Plane

end TranslationODE
end Heat.Flows
