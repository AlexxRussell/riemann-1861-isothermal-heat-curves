module

public import Heat.Flows.LocalMotionArcs
public import Heat.Helmholtz.Distance
public import Heat.Weighted.Cylinder

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic.Motion
open Heat.Helmholtz
open scoped ContDiff

variable (R : Motion) {B U : Set Point} {f g : Scalar} {x : Point}
    {I : Set ℝ} {u : ℝ → Scalar}

/-- Householder reflection about the bisecting plane. -/
lemma send_unit {v d : Point} (hv : v ⬝ᵥ v = 1) (hd : d ⬝ᵥ d = 1) :
    ∃ M : Mat, M * Mᵀ = 1 ∧ M *ᵥ v = d := by
  by_cases he : v = d
  · exact ⟨1,by simp,by simpa using he⟩
  let w := v-d
  let P := vecMulVec w w
  let a := 2 / (w ⬝ᵥ w)
  have hn : w ⬝ᵥ w ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr he)
  have ha : a * (w ⬝ᵥ w) = 2 := div_mul_cancel₀ _ hn
  have hp : P * P = (w ⬝ᵥ w) • P := by
    rw [show P = vecMulVec w w from rfl,vecMulVec_mul_vecMulVec,vecMulVec_smul]
  have ht : Pᵀ = P := transpose_vecMulVec _ _
  refine ⟨1 - a • P,?_,?_⟩
  · rw [transpose_sub,transpose_one,transpose_smul,ht,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,smul_mul_assoc,mul_smul_comm,
      hp,smul_smul a (w ⬝ᵥ w),ha,two_smul,smul_add]
    abel
  have hk : a * (w ⬝ᵥ v) = 1 := by
    have h₀ : w ⬝ᵥ w = 2 * (w ⬝ᵥ v) := by
      simp only [w,sub_dotProduct,dotProduct_sub,hv,hd,dotProduct_comm d v]
      ring
    rw [h₀] at ha
    linarith
  have he' : P *ᵥ v = (w ⬝ᵥ v) • w := by
    rw [show P = vecMulVec w w from rfl,vecMulVec_mulVec]
    funext i
    exact mul_comm _ _
  rw [sub_mulVec,one_mulVec,smul_mulVec,he',smul_smul,hk,one_smul]
  exact sub_sub_cancel _ _

def north : Point := ![0,0,1]

lemma cylinder {d : Point} (o : Point) (hd : d ⬝ᵥ d = 1) :
    ∃ R : Motion, R.t = o ∧ R.O *ᵥ north = d ∧
      (Support.radial o d).dist 0 ∘ R.act = Heat.Weighted.r := by
  obtain ⟨M,hM,he⟩ := send_unit (v := north) (by simp [north]) hd
  let T : Motion := ⟨M,o,hM⟩
  have hn : T.O *ᵥ north = d := he
  refine ⟨T,rfl,hn,?_⟩
  funext y
  have hp : proj d (T.act y - o) = M *ᵥ proj north y := by
    have hh : (M *ᵥ y) ⬝ᵥ d = y ⬝ᵥ north := by
      rw [← he]
      exact by simpa only [T,rev,transpose_transpose] using T.rev.scalar y north
    rw [act,show T.t = o from rfl,add_sub_cancel_right,show T.O = M from rfl,proj,proj,
      hh,mulVec_sub,mulVec_smul,he]
  have hh : (M *ᵥ proj north y) ⬝ᵥ (M *ᵥ proj north y) = proj north y ⬝ᵥ proj north y :=
    by simpa only [T,rev,transpose_transpose] using T.rev.scalar (proj north y) (proj north y)
  simp only [Function.comp_apply,Support.dist,hp,hh,Heat.Weighted.r]
  simp [proj,north,sq]
  rfl

end Quadratic.Motion
end Heat.Flows
