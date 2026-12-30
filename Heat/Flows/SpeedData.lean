module

public import Heat.Flows.SpeedObstruction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]

/-- The rank-one moving frame written with w equal to the product of
the drift coefficient b and the squared transverse speed z. -/
structure Data (K : Type*) [Field K] where
  R : Derivation ℤ K K
  D : Derivation ℤ K K
  T : Derivation ℤ K K
  w : K
  x : K
  β : K
  Y : K
  V : K
  r : K
  d : K
  c : K
  f : K
  h : K
  g : K
  e : K
  P : K
  Q : K
  L : K
  M : K

namespace Data

variable (S : Data K)

def U : K := S.L + S.M*S.w + 2*S.w^2
def W : K := S.β * S.V
def u : K := S.w⁻¹
def F : K := S.P*S.u+S.Q
def p : K := S.u*S.x
def y : K := S.c*S.u*S.Y
def v : K := S.c*S.u^2*S.W
def m : K := S.c*S.u^2*S.D S.x
def G : K := S.u^2*S.U
def J : K := S.M*S.u+4
def side : K := S.D S.L + S.D S.M * S.w + S.d * S.w * (S.M+4*S.w)
def N : K := S.u^2*S.side
def δ : Derivation ℤ K K := S.u • S.R
def τ : Derivation ℤ K K := (S.T S.u)⁻¹ • S.T
def logRate : K := 4 + 2*S.p - S.r*S.u

lemma δ_apply (x : K) : S.δ x = S.u * S.R x := by
  rw [δ,_root_.smul_apply,smul_eq_mul]

lemma τ_apply (x : K) : S.τ x = (S.T S.u)⁻¹ * S.T x := by
  rw [τ,_root_.smul_apply,smul_eq_mul]

end Data

end Speed
end Heat.Flows
