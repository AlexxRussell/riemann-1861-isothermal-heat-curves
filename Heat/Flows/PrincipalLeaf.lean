module

public import Heat.Flows.PrincipalRotate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Principal

/-- An adapted orthonormal frame and the independent entries of its
connection. The original fibre is tilted in the last two directions. -/
structure Leaf (K : Type*) [Field K] where
  U : Space K
  E : Triad K
  y : K
  a : K
  b : K
  g : K
  j : K
  k : K
  o : K
  p : K
  q : K

namespace Leaf
variable (A : Leaf K)

def R := A.U.walk A.E.r
def D := A.U.walk A.E.d
def N := A.U.walk A.E.t
def fibre := A.N + A.y • A.D
def s := A.j/A.g

lemma fibre_apply (x : K) : A.fibre x = A.N x+A.y*A.D x := rfl

end Leaf

structure Adapted (A : Leaf K) : Prop where
  metric : Metric A.E 1 1
  r : Angles A.E A.R A.a (A.y*A.g) (A.y*A.j)
  d : Angles A.E A.D A.b (A.y*A.j) (A.y*A.k)
  n : Angles A.E A.N (A.y*A.o) A.p A.q
  g : A.g ≠ 0
  y : A.y ≠ 0
  varying : A.fibre A.y ≠ 0
  a' : A.fibre A.a = 0
  b' : A.fibre A.b = 0
  g' : A.fibre A.g = 0
  j' : A.fibre A.j = 0
  k' : A.fibre A.k = 0
  o' : A.fibre A.o = 0
  p' : A.fibre A.p = 0
  q' : A.fibre A.q = 0
  stableR : ∀ x, A.fibre x = 0 → A.fibre (A.R x) = 0
  stableD : ∀ x, A.fibre x = 0 → A.fibre (A.D x) = 0

end Principal
end Developable
end Moving
end Heat.Flows
