module

public import Heat.Flows.TranslationPlaneIndependent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Frame
variable {P : Frame K} (h : P.Geometry)
include h

lemma Geometry.tu : P.T P.u = 0 := by
  have he := congrArg P.T h.coeff.1
  rw [Derivation.leibniz,h.basica,smul_zero,add_zero,smul_eq_mul,h.basicB] at he
  exact (mul_eq_zero.mp he).resolve_left h.positive

lemma Geometry.tc : P.T P.c = 0 := by
  have he := congrArg P.T h.coeff.2.2.1
  rw [Derivation.leibniz,h.basica,smul_zero,add_zero,smul_eq_mul,
    map_sub,h.basicL,h.basicB,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left h.positive

lemma Geometry.rc : P.R P.c = 0 := by
  have he := congrArg P.R h.coeff.2.2.1
  rw [Derivation.leibniz,h.translation,smul_zero,add_zero,smul_eq_mul,
    map_sub,h.fixedL,h.fixedB,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left h.positive

lemma Geometry.label (hR : P.R b = 0) (hN : P.N b = P.B) (hE : P.E b = P.y) :
    P.D b = 1 ∧ P.T b = 0 ∧ P.lap b = P.a^2 * P.w := by
  have hd : P.D b = 1 := by rw [D_apply,hE,inv_mul_cancel₀ h.transverse]
  refine ⟨hd,by rw [T_apply,hd,hN,hR];ring,?_⟩
  rw [lap,hR,hN,hE,map_zero,leaf h.basicB,h.fixedB,h.ey,h.coeff.2.2.2.1]
  ring

end Frame

end TranslationODE
end Heat.Flows
