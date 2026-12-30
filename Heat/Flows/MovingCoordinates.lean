module

public import Heat.Flows.MovingDivergence
public import Heat.Flows.MovingTangent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

/-- The three walks in an orthogonal frame, where the first two
coframe entries are exact differentials. -/
structure Coordinates (P : Space K) (E : Triad K) (S : Frame K) : Prop where
  m : Metric E S.O S.z
  R : P.walk E.r = S.R
  D : P.walk E.d = S.D
  T : P.walk E.t = S.T
  radial : ∃ r, E.r = S.O • P.grad r
  side : ∃ s, P.grad s = S.z • E.d

/-- Logarithmic derivatives, two shape entries and the two traces. -/
structure Scales (P : Space K) (E : Triad K) (S : Frame K) : Prop where
  ro : S.R S.O = 2*S.f*S.O
  do' : S.D S.O = 2*S.h*S.O
  to' : S.T S.O = 0
  dz : S.D S.z = 2*S.Y*S.z
  tz : S.T S.z = 2*S.V*S.z
  α : (act S.D E.r ⬝ᵥ E.d) * S.z = S.α
  β : (act S.D E.r ⬝ᵥ E.t) * S.z = S.β
  divr : P.div E.r = S.f+S.A+2*S.w
  divd : P.div E.d = S.h+S.F-2*S.Y

lemma same (L : Derivation ℤ K K) (v : Vec K) :
    2*(act L v ⬝ᵥ v) = L (v ⬝ᵥ v) := by
  rw [act_dot,dotProduct_comm v,two_mul]

lemma skew (L : Derivation ℤ K K) {u v : Vec K} (hu : u ⬝ᵥ v = 0) :
    act L u ⬝ᵥ v = -(act L v ⬝ᵥ u) := by
  have he := act_dot L u v
  rw [hu,map_zero,dotProduct_comm u] at he
  exact eq_neg_of_add_eq_zero_left he.symm

lemma zero_bracket (P : Space K) {u v : Vec K} {f : K}
    (hu : P.walk u f = 0 ∨ P.walk u f = 1)
    (hv : P.walk v f = 0 ∨ P.walk v f = 1) :
    (act (P.walk u) v-act (P.walk v) u) ⬝ᵥ P.grad f = 0 := by
  rw [← P.walk_apply,← P.bracket]
  rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    simp [hu,hv,Derivation.map_one_eq_zero]

end Moving
end Heat.Flows
