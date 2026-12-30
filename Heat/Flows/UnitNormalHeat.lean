module

public import Heat.Flows.UnitNormalGradient

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Patch
variable {U : Patch K} {x y : K} [CharZero K]

namespace Parallel
variable (h : U.Parallel)
include h

theorem operator :
    h.frameBase.Laplace h.surface.g U.q U.c U.z U.P.lap := by
  have tq : U.T U.q = 0 := by rw [tangent,h.basicL,mul_zero]
  have tc : U.T U.c = 0 := by rw [tangent,h.basicc,mul_zero]
  refine ⟨h.tg,tq,tc,h.tz,?_⟩
  intro f hf
  rw [Space.lap,h.gradient hf,Space.div_add,Space.div_smul,Space.div_smul,
    h.divergence,h.walk,h.transverse,← Space.lap,h.laps]
  unfold Base.evolution Base.error
  change _ = h.frameBase.R (h.frameBase.R f) + h.surface.g*h.frameBase.R f + U.q*U.D f +
    U.z*(U.D (U.D f)+U.c*U.D f)
  ring

def basicMode (U : Patch K) (x : K) :=
  U.T x = 0 ∧ U.T (U.P.lap x) = 0 ∧ U.T (U.P.lap (U.P.lap x)) = 0

lemma mode (hx : basicMode U x) : h.frameBase.Mode h.surface.g U.q U.c x :=
  h.operator.mode hx.1 hx.2.1 hx.2.2

theorem mean (h₀ : ∀ a b : K, a^2+b^2 = 0 → a = 0 ∧ b = 0)
    (hx : basicMode U x) (hy : basicMode U y)
    (hj : U.R x*U.D y-U.R y*U.D x ≠ 0) :
    U.D (U.A / U.H) = 0 := by
  have hn : h.frameBase.jac x y ≠ 0 := by
    rw [Base.jac,h.normal,h.normal]
    change U.R x/U.H*U.D y-U.R y/U.H*U.D x ≠ 0
    rw [show U.R x/U.H*U.D y-U.R y/U.H*U.D x = (U.R x*U.D y-U.R y*U.D x)/U.H by ring]
    exact div_ne_zero hj h.nzH
  exact h.flat.rigid h.operator ((h.mode hx).compatible (h.mode hy) hn) h₀

end Parallel
end Patch

end Moving
end Heat.Flows
