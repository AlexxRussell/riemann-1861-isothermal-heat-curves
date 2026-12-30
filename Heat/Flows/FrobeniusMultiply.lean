module

public import Heat.Flows.FrobeniusGraph
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear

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


def get (t : ℝ) : J.space E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ (J.clip t)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (J.space E).subtypeL)

def slope (t : ℝ) : J.space E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ (J.clip t)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (J.space E).subtypeL)

lemma derivative (w : J.space E) {t : ℝ} (ht : t ∈ J.inner) :
    HasDerivAt (fun s => J.get s w) (J.slope t w) t := w.property _ ht

lemma components (w : J.space E) (x : ↥J.whole) :
    ‖w.val.1 x‖ ≤ ‖w‖ ∧ ‖w.val.2 x‖ ≤ ‖w‖ := by
  change _ ≤ max ‖w.val.1‖ ‖w.val.2‖ ∧ _ ≤ max ‖w.val.1‖ ‖w.val.2‖
  exact ⟨(w.val.1.norm_coe_le_norm x).trans (le_max_left _ _),
    (w.val.2.norm_coe_le_norm x).trans (le_max_right _ _)⟩

def multiply (B : J.space (E →L[ℝ] E)) (w : J.space E) : J.space E :=
  ⟨(⟨fun x => B.val.1 x (w.val.1 x),B.val.1.continuous.clm_apply w.val.1.continuous⟩,
    ⟨fun x => B.val.2 x (w.val.1 x) + B.val.1 x (w.val.2 x),
      (B.val.2.continuous.clm_apply w.val.1.continuous).add
        (B.val.1.continuous.clm_apply w.val.2.continuous)⟩),
    fun _ hx => (J.derivative B hx).clm_apply (J.derivative w hx)⟩

lemma bound (B : J.space (E →L[ℝ] E)) (w : J.space E) :
    ‖J.multiply B w‖ ≤ 2*‖B‖*‖w‖ := by
  let z := J.multiply B w
  change max ‖z.val.1‖ ‖z.val.2‖ ≤ _
  apply max_le
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact ((B.val.1 x).le_opNorm (w.val.1 x)).trans (mul_le_mul
      ((J.components B x).1.trans (by linarith [norm_nonneg B])) (J.components w x).1
      (norm_nonneg _) (by positivity))
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have hr (A : E →L[ℝ] E) (y : E) (hA : ‖A‖ ≤ ‖B‖) (hy : ‖y‖ ≤ ‖w‖) :
      ‖A y‖ ≤ ‖B‖ * ‖w‖ :=
    (A.le_opNorm y).trans (mul_le_mul hA hy (norm_nonneg y) (norm_nonneg _))
  have h₁ := hr _ _ (J.components B x).2 (J.components w x).1
  have h₂ := hr _ _ (J.components B x).1 (J.components w x).2
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Segment
end Frobenius
end Heat.Flows
