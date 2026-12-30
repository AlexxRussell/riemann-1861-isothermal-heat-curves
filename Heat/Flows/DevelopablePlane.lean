module

public import Heat.Flows.DevelopableTest

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

/-- Coefficients in the principal frame of a flat leaf. L is the
unit derivative along its straight ruling. -/
structure Plane (K : Type*) [Field K] where
  P : Derivation ℤ K K
  L : Derivation ℤ K K
  a : K
  l : K
  s : K
  p : K
  q : K

namespace Plane
variable (F : Plane K)

def V := F.s • F.P + F.L
def δ := F.l⁻¹ • F.V
def D := F.L + F.a • F.δ
def c := F.a*F.s
def m := F.l*F.s
def d := F.q*F.m
def b := -F.d/F.c
def e := F.m-F.b*F.s
def T := (-F.c)⁻¹ • F.L
def t₁ := F.l+F.V F.l/F.l
def G := (F.l+F.a)/F.s^2-F.a+F.q-F.p/F.s
def B := -(F.l+F.a)/F.s^2-F.a

lemma v (x : K) : F.V x = F.s*F.P x+F.L x := rfl
lemma δ_apply (x : K) : F.δ x = F.l⁻¹ * F.V x := rfl
lemma D_apply (x : K) : F.D x = F.L x+F.a*F.δ x := rfl
lemma T_apply (x : K) : F.T x = (-F.c)⁻¹ * F.L x := rfl

end Plane

/-- The equations needed from flatness and the fibre brackets. -/
structure Laws (F : Plane K) : Prop where
  nz : F.l ≠ 0
  width : F.s ≠ 0
  bracket : ∀ x, F.L (F.P x)-F.P (F.L x) = F.a*F.P x
  ps : F.P F.s = F.l+F.a
  ls : F.L F.s = -F.a*F.s
  la : F.L F.a = F.a^2
  ll : F.L F.l = (F.a+F.q)*F.l
  lp : F.L F.p = -F.q*F.p
  lq : F.L F.q = -F.q^2
  pq : F.P F.q = -F.p*(F.a+F.q)
  va : F.V F.a = -F.l*(F.a+F.q)
  pt : F.P F.t₁ = F.V F.p+F.l*F.p

end Developable
end Moving
end Heat.Flows
