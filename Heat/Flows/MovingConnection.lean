module

public import Heat.Flows.MovingTriad

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

/-- Scaled orthogonal connection. Along R the transverse scale is
controlled by α. -/
structure Connection (E : Triad K) (S : Frame K) : Prop where
  m : Metric E S.O S.z
  rr : act S.R E.r = E.lin S.f (-(S.B*S.z)) 0
  rd : act S.R E.d = E.lin S.h S.α (-S.β)
  rt : act S.R E.t = E.lin 0 S.β S.α
  dr : act S.D E.r = E.lin S.h S.α S.β
  dd : act S.D E.d = E.lin (-S.α/(S.O*S.z)) (-S.Y) S.V
  dt : act S.D E.t = E.lin (-S.β/(S.O*S.z)) (-S.V) (-S.Y)
  tr : act S.T E.r = E.lin 0 S.β S.γ
  td : act S.T E.d = E.lin (-S.β/(S.O*S.z)) (-S.V) (S.F-S.Y)
  tt : act S.T E.t = E.lin (-S.γ/(S.O*S.z)) (S.Y-S.F) (-S.V)

structure Brackets (S : Frame K) : Prop where
  rd : ∀ a, S.R (S.D a) - S.D (S.R a) = -2*S.β*S.T a
  rt : ∀ a, S.R (S.T a) - S.T (S.R a) = (S.α-S.γ)*S.T a
  dt : ∀ a, S.D (S.T a) - S.T (S.D a) = -S.F*S.T a

namespace Brackets
variable {S : Frame K} (h : Brackets S)
include h

lemma rd' (v : Vec K) : act S.R (act S.D v) - act S.D (act S.R v)
    = (-2*S.β) • act S.T v := funext fun _ => h.rd _

lemma rt' (v : Vec K) : act S.R (act S.T v) - act S.T (act S.R v)
    = (S.α-S.γ) • act S.T v := funext fun _ => h.rt _

lemma dt' (v : Vec K) : act S.D (act S.T v) - act S.T (act S.D v)
    = (-S.F) • act S.T v := funext fun _ => h.dt _

lemma preserveR (x : K) (hx : S.T x = 0) : S.T (S.R x) = 0 := by
  simpa [hx] using h.rt x

lemma preserveD (x : K) (hx : S.T x = 0) : S.T (S.D x) = 0 := by
  simpa [hx] using h.dt x

end Brackets

end Moving
end Heat.Flows
