module

public import Heat.Flows.FrobeniusMultiply

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Segment
variable (J : Segment)


def acts : J.space (E →L[ℝ] E) →ₗ[ℝ] J.space E →ₗ[ℝ] J.space E :=
  LinearMap.mk₂ ℝ J.multiply
    (by
      intro A B f
      apply Subtype.ext
      apply Prod.ext
      · rfl
      apply ContinuousMap.ext
      intro x
      simp only [multiply,Submodule.coe_add,Prod.fst_add,Prod.snd_add,
        add_apply,ContinuousMap.coe_mk]
      abel)
    (by
      intro c A f
      apply Subtype.ext
      apply Prod.ext
      · rfl
      apply ContinuousMap.ext
      intro x
      simp [multiply,smul_add])
    (by
      intro A f g
      apply Subtype.ext
      apply Prod.ext <;> apply ContinuousMap.ext <;> intro x <;>
        simp [multiply,add_add_add_comm])
    (by
      intro c A f
      apply Subtype.ext
      apply Prod.ext <;> apply ContinuousMap.ext <;> intro x <;> simp [multiply,smul_add])

def lift : J.space (E →L[ℝ] E) →L[ℝ] J.space E →L[ℝ] J.space E :=
  LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := ↥(J.space (E →L[ℝ] E))) (F := ↥(J.space E)) (G := ↥(J.space E))
    (J.acts (E := E)) 2 (J.bound (E := E))

lemma product (B : J.space (E →L[ℝ] E)) (w : J.space E) (x : ℝ) :
    J.get x (J.lift B w) = J.get x B (J.get x w) := rfl

lemma product_rule (B : J.space (E →L[ℝ] E)) (w : J.space E) (x : ℝ) :
    J.slope x (J.lift B w) = J.slope x B (J.get x w) + J.get x B (J.slope x w) := rfl

end Segment
end Frobenius
end Heat.Flows
