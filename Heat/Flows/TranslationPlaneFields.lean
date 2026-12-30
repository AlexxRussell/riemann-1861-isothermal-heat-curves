module

public import Heat.Flows.TranslationODEStable

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

/-- The Cartesian derivatives of a height r with unit derivative
in one translation direction. Its normalized planar gradient is (n,m). -/
structure Plane (K : Type*) [Field K] where
  X : Derivation ℤ K K
  Y : Derivation ℤ K K
  Z : Derivation ℤ K K
  n : K
  m : K
  scale : K

namespace Plane
variable (P : Plane K)

def N : Derivation ℤ K K := P.n • P.X + P.m • P.Y
def E : Derivation ℤ K K := P.n • P.Y - P.m • P.X

def B := P.N P.scale / P.scale
def turn := P.E P.scale / P.scale
def curvature := P.X P.n+P.Y P.m

def frame : Frame K := ⟨P.Z,P.N,P.E,P.scale,P.B,P.turn,P.curvature⟩

lemma normal (f : K) : P.N f = P.n*P.X f + P.m*P.Y f := by
  simp [N,_root_.smul_apply]

lemma angular (f : K) : P.E f = P.n*P.Y f - P.m*P.X f := by
  simp [E,_root_.smul_apply]

structure Regular : Prop where
  scale_ne : P.scale ≠ 0
  unit : P.n^2+P.m^2 = 1
  fixed : P.Z P.scale = 0
  fixedn : P.Z P.n = 0
  fixedm : P.Z P.m = 0
  mixed : P.X (P.scale*P.m) = P.Y (P.scale*P.n)
  xy : ∀ f, P.X (P.Y f) = P.Y (P.X f)
  zx : ∀ f, P.Z (P.X f) = P.X (P.Z f)
  zy : ∀ f, P.Z (P.Y f) = P.Y (P.Z f)

end Plane

end TranslationODE
end Heat.Flows
