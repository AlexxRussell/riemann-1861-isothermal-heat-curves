module

public import Heat.Flows.ProportionInput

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
/-- The normalized coefficient system. The two directional derivatives
commute on the base. The moment and mixed equations are kept separate
so that the vanishing-constant-term case requires no divisions. -/
structure Equations (P : Model K) : Prop where
  nz : P.j ≠ 0
  width : P.w ≠ 0
  branch : P.i = P.j ∨ (P.i = 0 ∧ P.w = 1)
  tj : P.T P.j = 0
  ti : P.T P.i = 0
  tw : P.T P.w = 0
  tl : P.T P.l = 0
  dj : P.δ P.j = 2*P.j*P.w
  di : P.δ P.i = 2*P.i*P.w
  dw : P.δ P.w = -2*P.i*P.w
  Dj : P.D P.j = 0
  Di : P.D P.i = 0
  Dw : P.D P.w = 0
  tδ : ∀ {x}, P.T x = 0 → P.T (P.δ x) = 0
  tD : ∀ {x}, P.T x = 0 → P.T (P.D x) = 0
  commute : ∀ {x}, P.T x = 0 → P.δ (P.D x) = P.D (P.δ x)
  dl : P.δ P.l = 2*P.x-P.w*(1+P.l)
  A : P.A = 2*P.x+2*P.i*P.l
  rx : P.R P.x = ((P.w-2*P.i)*P.l-P.w)*P.x-2*P.L
  rL : P.R P.L = 2*(P.w*P.l-P.A-P.w)*P.L+P.U
  gamma : P.Γ = P.L-P.x^2-P.i*P.F*P.l^2-P.i*P.R P.l
  transverse : P.δ P.L-2*(P.w-2*P.i)*P.L+6*P.i*P.θ-P.x*(P.δ P.A-P.w*P.A) = 0
  force : 6*P.i*(P.R P.θ+(P.w+(4*P.i-P.w)*P.l)*P.θ+2*P.w*P.L)+(P.w-2*P.i)*P.U = 0
  mixed : 24*P.i*P.Γ*P.L-P.U*(P.δ P.A-P.w*P.A-4*P.i*P.w) = 0
  span : ∃ X Y Z, Span P X Y Z

end Proportion
end Shear
end Moving
end Heat.Flows
