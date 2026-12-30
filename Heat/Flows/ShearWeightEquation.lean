module

public import Heat.Flows.ShearWeightAction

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


namespace Exceptional
/-- Coefficients of the normalized drift, transverse and quadratic terms. -/
structure Table (K : Type*) where
  l : K
  m : K
  n : K
  o : K
  d : K
  t : K
  z : K
  i : K
  j : K
  k : K
  L : K

def Table.poly (x : K) (P : Table K) :=
  P.t+P.z*x-P.i*x^2-P.j*x^3-P.k*x^4-P.L*x^5

structure System (S : Frame K) (x : K) (P : Table K) : Prop extends
    Hyp S x, Profile S x P.l P.m P.n P.o where
  drift : P.d = p S x+P.n
  ct : Coeff S P.t
  cz : Coeff S P.z
  ci : Coeff S P.i
  cj : Coeff S P.j
  ck : Coeff S P.k
  cL : Coeff S P.L
  formula : drive S x P.o = P.poly x

structure Step (S : Frame K) (P : Table K) (a b : Slice K) : Prop where
  left : a.Fixed S
  right : b.Fixed S
  intercept : b.a = P.t*a.b
  slope : b.b = P.z*a.b-P.l*D S a.a
  first : P.i*a.b = P.l*W S P.o 1 a.b
  second : P.j*a.b = P.d*D S a.a+2*P.m*W S P.o 1 a.b
  third : P.k*a.b = W S P.o 2 (D S a.a)+(P.d+2*P.n)*W S P.o 1 a.b
  fourth : P.L*a.b = W S P.o 3 (W S P.o 1 a.b)

end Exceptional
end Shear
end Moving
end Heat.Flows
