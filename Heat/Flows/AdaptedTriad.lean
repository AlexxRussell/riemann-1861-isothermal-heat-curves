module

public import Heat.Flows.PrincipalResult
public import Heat.Flows.RulingDifferential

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

variable {E : Triad K} {O z H J y : K}
  {X Y : Derivation ℤ K K} {a b c d f g : K}

/-- The tilted orthonormal frame from the two scale factors. -/
def tiltFrame (E : Triad K) (H J y : K) : Triad K where
  r := H⁻¹ • E.r
  d := J⁻¹ • (E.d+y • E.t)
  t := J⁻¹ • (E.t+(-y) • E.d)

structure Scaled (E : Triad K) (O z H J y : K) : Prop where
  metric : Metric E O z
  normal : H^2 = O
  width : J^2 = z⁻¹*(1+y^2)
  nz : J ≠ 0

namespace Scaled
variable (m : Scaled E O z H J y)
include m

lemma nonzero : H ≠ 0 := by
  intro he
  exact m.metric.nzO (by rw [← m.normal,he]; simp)

lemma ortho : Metric (tiltFrame E H J y) 1 1 := by
  have h := m.metric
  have hn := m.nonzero
  have hj := m.nz
  refine ⟨one_ne_zero,one_ne_zero,?_,?_,?_,?_,?_,?_⟩
  · simp only [tiltFrame,smul_dotProduct,dotProduct_smul,smul_eq_mul,h.rr,← m.normal]
    field_simp
  · simp [tiltFrame,smul_dotProduct,dotProduct_smul,dotProduct_add,add_dotProduct,
      h.dd,h.dt,h.td,h.tt]
    apply mul_left_cancel₀ (pow_ne_zero 2 hj)
    rw [mul_one]
    conv => rhs; rw [m.width]
    field_simp
  · simp [tiltFrame,smul_dotProduct,dotProduct_smul,dotProduct_add,add_dotProduct,
      h.dd,h.dt,h.td,h.tt]
    apply mul_left_cancel₀ (pow_ne_zero 2 hj)
    rw [mul_one]
    conv => rhs; rw [m.width]
    field_simp
  · simp [tiltFrame,smul_dotProduct,dotProduct_smul,dotProduct_add,h.rd,h.rt]
  · simp [tiltFrame,smul_dotProduct,dotProduct_smul,dotProduct_add,h.rd,h.rt]
  · simp only [tiltFrame,smul_dotProduct,dotProduct_smul,dotProduct_add,add_dotProduct,
      h.dd,h.dt,h.td,h.tt,smul_eq_mul]
    ring

end Scaled

end Shear
end Moving
end Heat.Flows
