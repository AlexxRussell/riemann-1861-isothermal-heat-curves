module

public import Heat.Flows.MovingFrame

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

/-- The two quotient coordinates, their drift laws and the transverse speed.
The first seven scalar coefficients are independent of the fibre parameter. -/
structure Basic (S : Frame K) : Prop where
  nz : S.z ≠ 0
  varying : S.T S.z ≠ 0
  preserveR : ∀ x, S.T x = 0 → S.T (S.R x) = 0
  preserveD : ∀ x, S.T x = 0 → S.T (S.D x) = 0
  tO : S.T S.O = 0
  tA : S.T S.A = 0
  tb : S.T S.b = 0
  tP : S.T S.P = 0
  tQ : S.T S.Q = 0
  tf : S.T S.f = 0
  th : S.T S.h = 0
  rz : S.R S.z = -2*S.α*S.z
  dz : S.D S.z = 2*S.Y*S.z
  tz : S.T S.z = 2*S.V*S.z

/-- Scalar components of the flat curvature tensor and one commutator. -/
structure Curvature (S : Frame K) : Prop where
  ra : S.R S.α = -(S.D S.B-S.h*S.B)*S.z-S.B*S.z*S.Y-S.α^2+S.f*S.α-3*S.β^2
  rb : S.R S.β = (S.f-2*S.γ)*S.β-S.B*S.z*S.V
  rg : S.R S.γ = S.β^2-S.γ^2+S.f*S.γ-S.B*S.z*(S.F-S.Y)
  db : S.D S.β = S.T S.α+S.h*S.β-(S.α-S.γ)*S.V-2*S.β*(S.F-S.Y)
  tb : S.T S.β = S.D S.γ-S.h*S.γ-(S.α-S.γ)*(S.F-S.Y)+2*S.β*S.V
  comm : S.R S.Y + S.D S.α = -2*S.β*S.V
  rf : S.R S.F-S.R S.Y-S.h*S.γ+S.T S.β-(S.α-S.γ)*(S.F-S.Y) = 0

end Moving
end Heat.Flows
