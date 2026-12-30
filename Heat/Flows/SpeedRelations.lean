module

public import Heat.Flows.SpeedData

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {S : Data K}

/-- Basic quantities and the equations used in the elimination. There is
no nonvanishing hypothesis on c, so this includes straight normal geodesics. -/
structure Laws (S : Data K) : Prop where
  nz : S.w ≠ 0
  varying : S.T S.w ≠ 0
  preserveR : ∀ x, S.T x = 0 → S.T (S.R x) = 0
  preserveD : ∀ x, S.T x = 0 → S.T (S.D x) = 0
  tr : S.T S.r = 0
  td : S.T S.d = 0
  tc : S.T S.c = 0
  tf : S.T S.f = 0
  th : S.T S.h = 0
  tg : S.T S.g = 0
  te : S.T S.e = 0
  tP : S.T S.P = 0
  tQ : S.T S.Q = 0
  tL : S.T S.L = 0
  tM : S.T S.M = 0
  shape : S.x^2 + S.β^2 = S.U
  rw₀ : S.R S.w = (S.r-4*S.w-2*S.x)*S.w
  dw : S.D S.w = (S.d+2*S.Y)*S.w
  tw : S.T S.w = 2*S.V*S.w
  rx : S.R S.x = 2*S.x^2-S.U + S.f*S.x-S.L+S.c*S.P/2+S.c*S.w*(S.Q-S.Y)
  rb : S.R S.β = (S.f+2*S.x)*S.β - S.c*S.w*S.V
  db : S.D S.β = S.T S.x + 2*(S.w-S.x)*S.V + (S.h-2*S.F+2*S.Y)*S.β
  tb : S.T S.β = S.g - S.D S.x + S.h*S.x-2*(S.x+S.w)*(S.F-S.Y)+2*S.W
  jac : S.R S.F + 2*(S.D S.x+S.D S.w) + 2*S.T S.β = 0
  dy : S.D S.x = - S.R S.Y - S.e - 2*S.d*S.w - 4*S.w*S.Y - 2*S.W

lemma d_sq (T : Derivation ℤ K K) (x : K) : T (x^2) = 2*x*T x := by
  rw [pow_two,Derivation.leibniz,smul_eq_mul]; ring

lemma d_two (T : Derivation ℤ K K) : T 2 = 0 := by simpa using T.map_natCast 2

lemma d_four (T : Derivation ℤ K K) : T 4 = 0 := by simpa using T.map_natCast 4

end Speed
end Heat.Flows
