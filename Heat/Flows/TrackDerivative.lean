module

public import Heat.Flows.TrackAction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection


namespace Jet
variable {R : Type} [CommRing R]
variable {u w : Track p} {x y : Stream R} {r s : Four (Polynomial R)} {z : Four (Stream R)}

lemma sub (r s : Four (Polynomial R)) (z : Four (Stream R)) :
    contract (r-s) z = contract r z - contract s z := by
  simp only [contract,Pi.sub_apply,operate,map_sub,LinearMap.sub_apply,Finset.sum_sub_distrib]

lemma neg (r : Four (Polynomial R)) (z : Four (Stream R)) :
    contract (-r) z = -contract r z := by
  simp only [contract,Pi.neg_apply,operate,map_neg,LinearMap.neg_apply,Finset.sum_neg_distrib]

def partialAt (v : Labels) : Track p →+ Track p where
  toFun u j := diff v (u j)
  map_zero' := funext fun _ => diff_zero v
  map_add' u w := funext fun j => diff_add v (u j) (w j)

lemma commute (v w : Labels) (u : Track p) :
    partialAt v (partialAt w u) = partialAt w (partialAt v u) :=
  funext fun _ => Bivariate.comm v w _

lemma leibniz (v : Labels) (a : Poly p) (u : Track p) :
    partialAt v (operate a u) = operate (D v a) u + operate a (partialAt v u) :=
  Shift.leibniz (derivativeRing v p).deriv a u

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
