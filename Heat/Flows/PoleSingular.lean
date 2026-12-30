module

public import Heat.Flows.PoleProducts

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

variable [CharZero K]

lemma simple (h : Equations P) (hp : P.δ p = 1) (ht : P.T p = 0) (hy : P.T y = 0)
    (hb : RegularBalance P y) (hd : Quartic P.δ (p*y)) (ha : Reg P.δ p (p*y) a) :
    a = 0 := by
  have he := growth h hp ht Reg.param P.δ.map_one_eq_zero (by rw [hp]; ring)
    (by ring) (by simp [Derivation.leibniz,ht,hy]) hd ha
  have hh := vanish he hb
  exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num)))

lemma double (h : Equations P) (hp : P.δ p = 1) (ht : P.T p = 0) (hy : P.T y = 0)
    (hb : RegularBalance P y) (hd : Quartic P.δ (p^2*y)) (ha : Reg P.δ p (p^2*y) a) :
    a = 0 := by
  have hx : Reg P.δ p (p^2) 0 := by rw [pow_two]; exact Reg.param.erase
  have he := growth h hp ht hx (d_two P.δ) (by rw [d_sq,hp]; ring)
    (by rw [d_sq]; ring) (by simp [Derivation.leibniz,ht,hy]) hd ha
  have hh := vanish he hb
  exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num)))

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
