module

public import Heat.Flows.MovingOrthogonal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Patch
variable {U : Patch K}

namespace Regular
variable (a : U.Regular)
include a

variable [CharZero K]

omit a in
lemma log_eq (x z : K) (hz : z ≠ 0) : x = 2*(x/(2*z))*z := by field_simp

lemma divr : U.P.div U.E.r = U.f+U.A+2*(U.b*U.z) := by
  have hr : U.R U.O = U.O * U.P.walk (U.P.grad U.r) U.O := by
    simp only [R,E,Space.walk_apply,smul_dotProduct,smul_eq_mul]
  have hf : U.P.walk (U.P.grad U.r) U.O = 2*U.f := by
    have := a.nzO
    rw [f,hr]
    field_simp
  change U.P.div (U.O • U.P.grad U.r) = _
  rw [Space.div_smul,hf,← Space.lap,a.lapr,A,b]
  ring

lemma divd : U.P.div U.E.d = U.h+U.frame.F-2*U.frame.Y := by
  have he := a.laps
  rw [Space.lap,a.side,Space.div_smul] at he
  change U.z * U.P.div U.E.d + U.D U.z = _ at he
  have := a.nz
  change U.P.div U.E.d = U.h+(U.q/U.z+(U.c-U.h))-2*(U.D U.z/(2*U.z))
  field_simp
  linear_combination he

lemma scales : Scales U.P U.E U.frame := by
  refine ⟨log_eq _ _ a.nzO,log_eq _ _ a.nzO,a.to',log_eq _ _ a.nz,log_eq _ _ a.nz,
    ?_,rfl,a.divr,a.divd⟩
  simp only [Frame.α,Frame.w,frame]
  ring

end Regular
end Patch

end Moving
end Heat.Flows
