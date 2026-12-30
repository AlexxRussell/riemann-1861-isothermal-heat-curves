module

public import Heat.Flows.FocalVariation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

/-- Coefficients in the orthogonal frame rescaled to unit normal speed.
Here g is the trace, x half the difference of diagonal entries and β
the off-diagonal entry of the shape operator. -/
structure Surface (K : Type*) [Field K] where
  P : Base K
  g : K
  q : K
  c : K
  z : K
  x : K
  β : K
  Y : K
  V : K

namespace Surface
variable (S : Surface K)

def α := S.g/2 + S.x
def γ := S.g/2 - S.x
def U := S.x^2+S.β^2
def e := S.g^2/4-S.U
def F := S.q/S.z+S.c
def J := S.x*S.Y+S.β*S.V
def lap := S.q+S.c*S.z

structure Flat : Prop where
  nz : S.z ≠ 0
  tg : S.P.T S.g = 0
  bracket : ∀ f, S.P.R (S.P.T f) - S.P.T (S.P.R f) = 2*S.x*S.P.T f
  rz : S.P.R S.z = -2*S.α*S.z
  rg : S.P.R S.g = -S.g^2/2-2*S.U
  rx : S.P.R S.x = -S.g*S.x-2*S.β^2
  rb : S.P.R S.β = -2*S.γ*S.β
  ry : S.P.R S.Y + S.P.D S.α = -2*S.β*S.V
  rv : S.P.R S.V = 2*S.x*S.V-S.P.T S.α
  db : S.P.D S.β = S.P.T S.α-2*S.x*S.V-2*S.β*(S.F-S.Y)
  tb : S.P.T S.β = S.P.D S.γ-2*S.x*(S.F-S.Y)+2*S.β*S.V
  rf : S.P.R S.F = -S.P.D S.g+4*S.x*(S.F-S.Y)-4*S.β*S.V

end Surface

end Focal
end Heat.Flows
