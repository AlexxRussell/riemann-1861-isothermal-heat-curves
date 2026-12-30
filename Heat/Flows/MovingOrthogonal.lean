module

public import Heat.Flows.MovingPatch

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

lemma nzO : U.O ≠ 0 := by
  intro hz
  have := a.norm
  rw [hz,zero_mul] at this
  exact zero_ne_one this

lemma nzH : U.H ≠ 0 := by
  intro hz
  exact a.nzO (by simp [O,hz])

lemma tz : U.T U.z ≠ 0 := by
  rw [tangent]
  exact mul_ne_zero (div_ne_zero a.nzH a.nz) a.varying

lemma to' : U.T U.O = 0 := by rw [tangent,a.basicO,mul_zero]

lemma side : U.P.grad U.s = U.z • U.E.d := by
  simp [E,smul_smul,a.nz]

lemma metric : Metric U.E U.O U.z := by
  have hn : U.O*(U.P.grad U.r ⬝ᵥ U.P.grad U.r) = 1 := a.norm
  have hz : U.P.grad U.s ⬝ᵥ U.P.grad U.s = U.z := rfl
  have hz' := a.nz
  refine ⟨a.nzO,a.nz,?_,?_,?_,?_,?_,?_⟩
  · simp only [E,smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,mul_one]
  · simp only [E,smul_dotProduct,dotProduct_smul,smul_eq_mul,hz]
    field_simp
  · simp only [E,smul_dotProduct,dotProduct_smul,smul_eq_mul,cross_dot_cross,a.orth,hz,
      zero_mul,sub_zero]
    rw [← mul_assoc,← sq,div_pow,← O]
    field_simp
    linear_combination hn
  · simp [E,smul_dotProduct,dotProduct_smul,a.orth]
  · simp [E,smul_dotProduct,dotProduct_smul,dot_self_cross]
  · simp [E,smul_dotProduct,dotProduct_smul,dot_cross_self]

lemma coordinates : Coordinates U.P U.E U.frame :=
  ⟨a.metric,rfl,rfl,rfl,⟨U.r,rfl⟩,⟨U.s,a.side⟩⟩

end Regular
end Patch

end Moving
end Heat.Flows
