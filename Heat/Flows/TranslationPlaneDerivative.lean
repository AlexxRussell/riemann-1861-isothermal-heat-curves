module

public import Heat.Flows.TranslationPlaneFields

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Plane
variable {P : Plane K}
variable (h : P.Regular)
include h

lemma Regular.normal : P.N P.scale = P.scale*P.B := by
  rw [B,mul_div_cancel₀ _ h.scale_ne]

lemma Regular.angular : P.E P.scale = P.scale*P.turn := by
  rw [turn,mul_div_cancel₀ _ h.scale_ne]

lemma Regular.curl : P.X P.m - P.Y P.n = P.turn := by
  have he := h.mixed
  rw [Derivation.leibniz,Derivation.leibniz] at he
  simp only [smul_eq_mul] at he
  apply mul_left_cancel₀ h.scale_ne
  rw [← h.angular,P.angular]
  linear_combination he

lemma Regular.constant (D : Derivation ℤ K K) [CharZero K] :
    P.n*D P.n + P.m*D P.m = 0 := by
  have he := congrArg D h.unit
  rw [map_add,d_sq,d_sq,D.map_one_eq_zero] at he
  linear_combination he/2

lemma Regular.ZN (f : K) : P.Z (P.N f) = P.N (P.Z f) := by
  simp only [P.normal,map_add,Derivation.leibniz,smul_eq_mul,h.fixedn,h.fixedm,
    h.zx,h.zy,mul_zero,add_zero]

lemma Regular.ZE (f : K) : P.Z (P.E f) = P.E (P.Z f) := by
  simp only [P.angular,map_sub,Derivation.leibniz,smul_eq_mul,h.fixedn,h.fixedm,
    h.zx,h.zy,mul_zero,add_zero]

lemma Regular.fixedB : P.Z P.B = 0 := by
  have he := congrArg P.Z h.normal
  rw [h.ZN,h.fixed,map_zero,Derivation.leibniz,h.fixed,smul_zero,add_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left h.scale_ne

lemma Regular.fixedK : P.Z P.curvature = 0 := by
  simp only [curvature,map_add,h.zx,h.zy,h.fixedm,h.fixedn,map_zero,zero_add]

end Plane

end TranslationODE
end Heat.Flows
