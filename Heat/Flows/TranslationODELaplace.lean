module

public import Heat.Flows.TranslationODENormalize

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

namespace Frame
variable (P : Frame K)

def main (f : K) := P.R (P.R f) +
  (P.a^2 * P.R (P.R f) + P.a*(P.B+P.k)*P.R f + 2*P.a*P.B*P.D (P.R f) +
    (P.B*P.D P.B+P.J+P.k*P.B)*P.D f + P.B^2*P.D (P.D f))

variable {P} (H : P.Geometry)
include H

lemma Geometry.laplacian (hf : P.T f = 0) :
    P.lap f = P.main f + P.D (P.D f)*P.y^2 := by
  unfold lap main
  rw [leaf hf, H.angular_eq f, map_add,Derivation.leibniz,Derivation.leibniz,
    Derivation.leibniz,H.normal,leaf (H.basicR hf),leaf (H.basicD hf),leaf H.basicB,
    H.fixedB,H.ey,H.angular_eq (P.D f),H.commute]
  simp only [smul_eq_mul]
  ring

lemma Geometry.main (hf : P.T f = 0) : P.T (P.main f) = 0 := by
  simp only [Frame.main,map_add,Derivation.leibniz,d_sq,d_two,H.basica,H.basicB,
    H.basick,H.basicJ,H.basicD H.basicB,H.basicD hf,H.basicR hf,H.basicR (H.basicR hf),
    H.basicD (H.basicR hf),H.basicD (H.basicD hf),smul_zero,mul_zero,add_zero]

lemma Geometry.affine [CharZero K] (hf : P.T f = 0) (hg : P.T (P.lap f) = 0) :
    P.D (P.D f) = 0 := by
  have hs := H.laplacian hf
  exact (H.linear (a := P.main f - P.lap f) (b := P.D (P.D f))
    (by rw [map_sub,H.main hf,hg,sub_zero]) (H.basicD (H.basicD hf))
    (by linear_combination -hs)).2

lemma Geometry.evolution [CharZero K] (hf : P.T f = 0) (hg : P.T (P.lap f) = 0) :
    P.lap f = evolve P.D P.R (P.a^2) P.c P.u P.w f := by
  rw [H.laplacian hf,Frame.main,H.affine hf hg,evolve,H.du,add_sub_cancel_right,
    ← H.coeff.2.2.2.1]
  have h₁ := H.coeff.1
  have h₂ := H.coeff.2.1
  linear_combination -2*P.a*P.D (P.R f)*h₁ - P.a*P.R f*h₂

end Frame

end TranslationODE
end Heat.Flows
