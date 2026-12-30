module

public import Heat.Flows.ScalarMapTilt

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


/-- Real germ fields have no nontrivial isotropic vectors. -/
def Anisotropic (K : Type*) [Field K] : Prop := ∀ v : Vec K, v ⬝ᵥ v = 0 → v = 0

lemma Anisotropic.one (h : Anisotropic K) (y : K) : 1+y^2 ≠ 0 := by
  intro he
  have hi := h ![1,y,0] (by simpa [dotProduct,Fin.sum_univ_three,sq] using he)
  exact one_ne_zero (congrFun hi 0)

variable {E : Triad K} {S : Frame K} {u A B y : K}

lemma axis_ne (m : Metric E S.O S.z) (r y : K) : axis E y r ≠ 0 := by
  have hi : axis E y r ⬝ᵥ E.d = S.z⁻¹ := by
    simp [axis,add_dotProduct,smul_dotProduct,m.dd,m.td,m.rd]
  intro he
  rw [he,zero_dotProduct] at hi
  exact inv_ne_zero m.nz hi.symm

lemma axis_length (m : Metric E S.O S.z) (hn : S.B ≠ 0) (hb : B = param S*(1+y^2)) :
    axis E y (offset S u A B) ⬝ᵥ axis E y (offset S u A B) =
      B*(1+tiltSquare S u A B) := by
  have hh : S.h ≠ 0 := by intro he; exact hn (by rw [Frame.B,he,mul_zero])
  have ho := m.nzO
  have hz := m.nz
  simp only [axis,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    m.rr,m.dd,m.tt,m.rd,m.rt,m.dr,m.dt,m.tr,m.td]
  rw [hb]
  unfold param offset Frame.B tiltSquare
  field_simp
  ring

end Shear
end Moving
end Heat.Flows
