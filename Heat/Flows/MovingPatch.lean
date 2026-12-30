module

public import Heat.Flows.MovingFlat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

/-- Squared speed of a coordinate. -/
def Space.speed (P : Space K) (f : K) := P.grad f ⬝ᵥ P.grad f

/-- Differentiation along the unnormalized tangent to the common levels. -/
def Space.fibre (P : Space K) (r s f : K) := P.grad r ⨯₃ P.grad s ⬝ᵥ P.grad f

/-- Orthogonal quotient coordinates with Laplacians affine in the
varying squared speed. No principal curvatures are chosen. -/
structure Patch (K : Type*) [Field K] where
  P : Space K
  r : K
  s : K
  H : K
  p : K
  d : K
  q : K
  c : K

namespace Patch
variable (U : Patch K)

def z : K := U.P.speed U.s
def O : K := U.H^2
def E : Triad K where
  r := U.O • U.P.grad U.r
  d := U.z⁻¹ • U.P.grad U.s
  t := (U.H/U.z) • (U.P.grad U.r ⨯₃ U.P.grad U.s)
def R := U.P.walk U.E.r
def D := U.P.walk U.E.d
def T := U.P.walk U.E.t
def f := U.R U.O/(2*U.O)
def h := U.D U.O/(2*U.O)
def A := U.O*U.p+U.f
def b := U.O*U.d/2
def frame : Frame K where
  R := U.R
  D := U.D
  T := U.T
  O := U.O
  A := U.A
  b := U.b
  P := U.q
  Q := U.c-U.h
  f := U.f
  h := U.h
  z := U.z
  x := (act U.D U.E.r ⬝ᵥ U.E.d)*U.z - (U.A/2+2*(U.b*U.z))
  β := (act U.D U.E.r ⬝ᵥ U.E.t)*U.z
  Y := U.D U.z/(2*U.z)
  V := U.T U.z/(2*U.z)

structure Regular : Prop where
  norm : U.O * U.P.speed U.r = 1
  orth : U.P.grad U.r ⬝ᵥ U.P.grad U.s = 0
  nz : U.z ≠ 0
  lapr : U.P.lap U.r = U.p + U.d*U.z
  laps : U.P.lap U.s = U.q + U.c*U.z
  varying : U.P.fibre U.r U.s U.z ≠ 0
  basicO : U.P.fibre U.r U.s U.O = 0
  basicp : U.P.fibre U.r U.s U.p = 0
  basicd : U.P.fibre U.r U.s U.d = 0
  basicL : U.P.fibre U.r U.s U.q = 0
  basicc : U.P.fibre U.r U.s U.c = 0

lemma tangent (x : K) : U.T x = (U.H/U.z) * U.P.fibre U.r U.s x := by
  simp only [T,Space.walk_apply,E,Space.fibre,smul_dotProduct,smul_eq_mul]

end Patch

end Moving
end Heat.Flows
