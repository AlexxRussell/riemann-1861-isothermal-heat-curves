module

public import Heat.Flows.PoleSecond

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

lemma second (h : Equations P) (ht : P.T a = 0)
    (hz : P.δ (P.δ a) = 0) (he : P.B₂ a b = 0) : RegularBalance P b := by
  intro p s hp l
  have hf : Poly P.δ p P.F := .const h.flatF
  have ha := affine hp hz
  have hd := affine hp (slope h ht hz)
  have hk := ha.derivative hp
  rw [collect hz he]
  refine Low.sub (Low.sub (Low.sub (Low.sub (Low.sub (Low.sub
    (Low.add (Low.add (Low.add (l.regular ?_) (Low.left ?_ l.self))
      (Low.left ?_ l.first)) (Low.left ?_ l.second))
    (Low.left ?_ l.side)) (Low.left ?_ l.side₁))
    (Low.left ?_ l.sq)) (Low.left ?_ l.prod)) (Low.left ?_ l.prod₂)) (Low.left ?_ l.energy)
  repeat' first
    | exact ha
    | exact hd
    | exact hk
    | exact hf
    | apply Poly.add
    | apply Poly.sub
    | apply Poly.neg
    | apply Poly.mul
    | apply Poly.sq
    | apply Poly.cube
    | apply poly_num

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
