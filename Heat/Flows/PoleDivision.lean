module

public import Heat.Flows.PoleFourth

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


namespace Pole
variable {P : Model K} {δ : Derivation ℤ K K}
    {p x y u v k a b c d f g s q w t : K}

lemma Quartic.horizontal (ha : Quartic P.δ a) (h : Equations P) (ht : P.T a = 0) :
    Quartic P.δ (P.D a) := by
  unfold Quartic at *
  rw [h.commute ht,h.commute (h.tδ ht),h.commute (h.tδ (h.tδ ht)),
    h.commute (h.tδ (h.tδ (h.tδ ht))),h.commute (h.tδ (h.tδ (h.tδ (h.tδ ht)))),ha,map_zero]

lemma Quartic.scale (ha : Quartic δ a) (hb : δ b = 0) : Quartic δ (b*a) := by
  unfold Quartic at *
  simp [Derivation.leibniz,smul_eq_mul,hb,ha]

lemma affine (hp : δ p = 1) (ha : δ (δ a) = 0) : Poly δ p a := by
  have ht := Poly.coord (δ := δ) (p := p)
  have hh : δ (a-p*δ a) = 0 := by
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,ha]
    ring
  simpa only [sub_add_cancel] using (Poly.const hh).add (ht.mul (Poly.const ha))

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
