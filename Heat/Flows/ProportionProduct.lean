module

public import Heat.Flows.ProportionBalance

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
/-- The speed, shears and potentials after normalizing the radial
derivative. R holds the second label fixed while δ differentiates
in the new transverse coordinate. -/
structure Model (K : Type*) [Field K] where
  T : Derivation ℤ K K
  R : Derivation ℤ K K
  δ : Derivation ℤ K K
  j : K
  i : K
  w : K
  x : K
  A : K
  L : K
  θ : K
  U : K
  l : K

def normalize (S : Frame K) (a u c n v : K) : Model K where
  T := S.T
  R := n • S.R
  δ := (n*w S c/S.h) • S.D
  j := n^2*S.O
  i := n*rate S c*S.O
  w := n*w S c
  x := n*a
  A := n*S.A
  L := n^2*S.L
  θ := n^2*S.B*S.P/2
  U := 6*n^3*S.M*u
  l := (S.f+v)/w S c

namespace Model
variable (P : Model K)

def F := P.w+P.i
def D := P.R+(-P.l) • P.δ
def Γ := P.θ-P.w*P.x

lemma horizontal (x : K) : P.D x = P.R x+(-P.l)*P.δ x := rfl

lemma radial (x : K) : P.R x = P.D x+P.l*P.δ x := by rw [P.horizontal]; ring

end Model

end Proportion
end Shear
end Moving
end Heat.Flows
