module

public import Heat.Flows.TranslationODEBasic

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

namespace Frame
variable {P : Frame K}

variable (H : P.Geometry)
include H

lemma Geometry.laws :
    P.B*P.D P.J = (P.L-P.k)*P.J ∧ P.D P.L = 2*P.L+P.k := by
  have ha : P.T (P.B*P.D P.J - (P.L-P.k)*P.J) = 0 := by
    simp only [map_sub,Derivation.leibniz,H.basicB,H.basicD H.basicJ,H.basicJ,H.basicL,H.basick,
      smul_zero,sub_zero,add_zero]
  have hb : P.T (2*P.L+P.k-P.D P.L) = 0 := by
    simp only [map_sub,map_add,Derivation.leibniz,H.basicD H.basicL,H.basicL,H.basick,
      d_two,smul_zero,add_zero,sub_zero]
  have he : P.B*P.D P.J - (P.L-P.k)*P.J + (2*P.L+P.k-P.D P.L)*P.y^2 = 0 := by
    have hh := H.bracket P.y
    rw [H.ey,H.ny,map_add,Derivation.leibniz,d_sq,leaf H.basicJ,H.fixedJ,
      H.ny,H.ey,H.angular_eq P.L,smul_eq_mul,smul_eq_mul] at hh
    linear_combination hh
  obtain ⟨hz,hw⟩ := H.linear ha hb he
  exact ⟨sub_eq_zero.mp hz,(sub_eq_zero.mp hw).symm⟩

end Frame

end TranslationODE
end Heat.Flows
