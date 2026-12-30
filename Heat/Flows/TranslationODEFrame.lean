module

public import Heat.Flows.TranslationODEExact

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]

/-- R is a unit translation, N the normalized gradient of the
height profile in the perpendicular plane, E its quarter turn. -/
structure Frame (K : Type*) [Field K] where
  R : Derivation ℤ K K
  N : Derivation ℤ K K
  E : Derivation ℤ K K
  a : K
  B : K
  y : K
  k : K

namespace Frame
variable (P : Frame K)

def D : Derivation ℤ K K := P.y⁻¹ • P.E
def T : Derivation ℤ K K := P.N - P.a • P.R - P.B • P.D
def L : K := P.D P.B-P.B-P.k
def J : K := P.B*P.D P.k+P.k^2
def lap (f : K) :=
  P.R (P.R f) + P.N (P.N f) + P.E (P.E f) + P.k*P.N f - P.y*P.E f

lemma D_apply (f : K) : P.D f = P.y⁻¹ * P.E f := by
  simp [D,_root_.smul_apply]

lemma T_apply (f : K) : P.T f = P.N f - P.a*P.R f - P.B*P.D f := by
  simp [T,_root_.smul_apply]

structure Geometry : Prop where
  positive : P.a ≠ 0
  transverse : P.y ≠ 0
  varying : P.T P.y ≠ 0
  translation : P.R P.a = 0
  normal : P.N P.a = P.a*P.B
  angular : P.E P.a = P.a*P.y
  basicB : P.T P.B = 0
  basick : P.T P.k = 0
  fixedB : P.R P.B = 0
  fixedk : P.R P.k = 0
  commuteN : ∀ f, P.R (P.N f) = P.N (P.R f)
  commuteE : ∀ f, P.R (P.E f) = P.E (P.R f)
  bracket : ∀ f, P.N (P.E f)-P.E (P.N f) = -P.y*P.N f - P.k*P.E f
  flat : P.N P.k = P.E P.y-P.y^2-P.k^2

end Frame

end TranslationODE
end Heat.Flows
