module

public import Heat.Flows.MovingScales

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

lemma brackets : Brackets U.frame := a.coordinates.brackets a.scales

lemma tf : U.T U.f = 0 := by
  have hr : U.T (U.R U.O) = 0 := a.brackets.preserveR U.O a.to'
  simp [f,Derivation.leibniz_div,Derivation.leibniz,d_two,hr,a.to']

lemma th : U.T U.h = 0 := by
  have hd : U.T (U.D U.O) = 0 := a.brackets.preserveD U.O a.to'
  simp [h,Derivation.leibniz_div,Derivation.leibniz,d_two,hd,a.to']

lemma basic : Basic U.frame := by
  have tp : U.T U.p = 0 := by rw [tangent,a.basicp,mul_zero]
  have td : U.T U.d = 0 := by rw [tangent,a.basicd,mul_zero]
  have tL : U.T U.q = 0 := by rw [tangent,a.basicL,mul_zero]
  have tc : U.T U.c = 0 := by rw [tangent,a.basicc,mul_zero]
  have tA : U.T U.A = 0 := by simp [A,Derivation.leibniz,a.to',a.tf,tp]
  have tb : U.T U.b = 0 := by simp [b,half,Derivation.leibniz,a.to',td]
  have tQ : U.T (U.c-U.h) = 0 := by rw [map_sub,tc,a.th,sub_zero]
  exact ⟨a.nz,a.tz,a.brackets.preserveR,a.brackets.preserveD,a.to',tA,tb,tL,tQ,
    a.tf,a.th,a.coordinates.rz a.scales,a.scales.dz,a.scales.tz⟩

lemma curvature : Curvature U.frame :=
  (a.coordinates.connection a.scales).flat a.brackets a.basic

lemma no_drift : U.d = 0 := by
  have h₀ : U.O*U.d/2 = 0 := a.basic.no_drift a.curvature
  rw [div_eq_zero_iff] at h₀
  exact (mul_eq_zero.mp (h₀.resolve_right two_ne_zero)).resolve_left a.nzO

end Regular
end Patch

end Moving
end Heat.Flows
