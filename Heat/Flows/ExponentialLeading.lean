module

public import Heat.Flows.ExponentialVanishing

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


namespace Proportion

open TranslationODE

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable (h : Equations P)
include h

variable [CharZero K]

lemma highest (hi : P.i = 0) (ha : Fraction P.δ a) (hb : Fraction P.δ b)
    (hf : Fraction P.δ f) (hg : Fraction P.δ g)
    (hd : Fraction P.δ (P.D f)) (hk : Fraction P.δ (P.D g))
    (he : P.l = a+P.j*b) (hx : P.x = f+P.j*g) : b*g = 0 := by
  let u := a*f
  let v := a*g+b*f
  let t := b*g
  have hu := ha.mul hf
  have hv := (ha.mul hg).add (hb.mul hf)
  have ht := hb.mul hg
  have hw := h.residue hi
  have hh : P.l*P.x = u+P.j*v+P.j^2*t := by rw [he,hx]; unfold u v t; ring
  have hm := h.moment hi
  rw [hh,map_add,map_add,Derivation.leibniz P.δ P.j v,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz P.δ (P.j^2) t,smul_eq_mul,smul_eq_mul,d_sq,h.dj,hw,hx,map_add P.D,Derivation.leibniz P.D P.j g,
    smul_eq_mul,smul_eq_mul,h.Dj] at hm
  have h₂ := Fraction.two P.δ
  have h₄ := Fraction.basic (d_four P.δ)
  have hz : P.δ t+4*t = 0 := by
    apply h.lift hw ((hu.derivative.add hd).add (h₂.mul hf))
      ((((hv.derivative.add (h₂.mul hv)).add hk).add (h₂.mul hg)).add
        (h₂.mul (Fraction.basic (h.basic_ratio hi))))
      (ht.derivative.add (h₄.mul ht))
    have hn : P.Γ/P.j*P.j = P.Γ := div_mul_cancel₀ _ h.nz
    change P.δ u+P.D f+2*f+P.j*(P.δ v+2*v+P.D g+2*g+2*(P.Γ/P.j))+
      P.j^2*(P.δ t+4*t) = 0
    linear_combination hm+2*hn
  exact ht.eigen (show P.δ (-4) = 0 by rw [map_neg,d_four,neg_zero])
    (by norm_num) (by change P.δ t = -4*t; linear_combination hz)

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
