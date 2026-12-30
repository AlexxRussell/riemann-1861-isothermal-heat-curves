module

public import Heat.Flows.PoleDivision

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

/-- A possible pole with leading coefficient a, scaled by x.
Only x=p and x=p² will be used. -/
structure Growth (P : Model K) (p x k y a : K) : Prop where
  hp : P.δ p = 1
  x0 : Reg P.δ p x 0
  hk : P.δ k = 0
  scale : p*P.δ x = k*x
  head : Reg P.δ p (x*y) a
  side : Poly P.δ p (x*p*P.D y)

lemma along (h : Equations P) (hp : P.δ p = 1) (ht : P.T p = 0) : P.δ (P.D p) = 0 := by
  rw [h.commute ht,hp,Derivation.map_one_eq_zero]

variable [CharZero K]

lemma growth (h : Equations P) (hp : P.δ p = 1) (ht : P.T p = 0)
    (hx : Reg P.δ p x 0) (hk : P.δ k = 0) (he : p*P.δ x = k*x)
    (hv : p*P.D x = k*x*P.D p) (ht' : P.T (x*y) = 0)
    (hd : Quartic P.δ (x*y)) (ha : Reg P.δ p (x*y) a) : Growth P p x k y a := by
  have hu := (hd.horizontal h ht').poly hp
  have hr : Poly P.δ p (x*y) := ⟨_,ha⟩
  have hh : x*p*P.D y = p*P.D (x*y)-k*(x*y)*P.D p := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination -y*hv
  refine ⟨hp,hx,hk,he,ha,?_⟩
  rw [hh]
  exact (Poly.coord.mul hu).sub (((Poly.const hk).mul hr).mul (.const (along h hp ht)))

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
