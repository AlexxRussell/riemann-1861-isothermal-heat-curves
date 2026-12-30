module

public import Heat.Flows.SpeedExclusion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

/-- Coefficients for three scaled orthogonal vector fields. We keep the
metric coefficient O = H² instead of adjoining a logarithm of H. -/
structure Frame (K : Type*) [Field K] where
  R : Derivation ℤ K K
  D : Derivation ℤ K K
  T : Derivation ℤ K K
  O : K
  A : K
  b : K
  P : K
  Q : K
  f : K
  h : K
  z : K
  x : K
  β : K
  Y : K
  V : K

namespace Frame

variable (S : Frame K)

def w : K := S.b * S.z
def B : K := S.O * S.h
def F : K := S.P / S.z + S.Q
def α : K := S.A / 2 + 2 * S.w + S.x
def γ : K := S.A / 2 - S.x
def L : K := (S.f * S.A - S.A^2 / 2 - S.R S.A - S.B * S.P) / 2
def M : K := S.f * S.b - S.R S.b - (S.B * S.Q + (S.D S.B - S.h * S.B)) / 2

def data : Data K where
  R := S.R
  D := S.D
  T := S.T
  w := S.w
  x := S.x
  β := S.β
  Y := S.Y
  V := S.V
  r := S.R S.b / S.b - S.A
  d := S.D S.b / S.b
  c := S.B / S.b
  f := S.f - S.A
  h := S.h
  g := S.D S.A / 2 - S.h * S.A / 2
  e := S.D S.A / 2
  P := S.b * S.P
  Q := S.Q
  L := S.L
  M := S.M / S.b

end Frame

end Moving
end Heat.Flows
