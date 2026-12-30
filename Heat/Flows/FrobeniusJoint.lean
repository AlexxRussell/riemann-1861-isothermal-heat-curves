module

public import Heat.Flows.FrobeniusRectangle
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J K : Segment} {x y : ℝ} {A B : ℝ → ℝ → E →L[ℝ] E}


variable {u : ℝ → ℝ → E}

def differential (a b : E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

lemma Horizontal.increment (h : Horizontal J K A B u) (hx : x ∈ J.inner) (hy : y ∈ K.inner)
    (hc : ContinuousAt (Function.uncurry A) (x,y)) :
    HasFDerivAt (fun z : ℝ × ℝ => u z.1 z.2 - u x z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (A x y (u x y))) (x,y) := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let v := A x y (u x y)
  have he : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), z ∈ J.inner ×ˢ K.inner ∧
      ‖A z.1 z.2 (u z.1 z.2) - v‖ < ε := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show (x,y) ∈ J.inner ×ˢ K.inner from ⟨hx,hy⟩),
      (hc.clm_apply (h.cont x hx y hy)).eventually (ball_mem_nhds v hε)] with z hz hz'
    exact ⟨hz,by simpa only [mem_ball,dist_eq_norm,Function.uncurry] using hz'⟩
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hδ) ht] with z hz
  let G := fun r : ℝ => u r z.2 - r • v
  have H : ‖G z.1 - G x‖ ≤ ε * ‖z.1 - x‖ := by
    apply (convex_ball x δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun r => A r z.2 (u r z.2) - v) _ _ (mem_ball_self hδ) hz.1
    · intro r hr
      have e := (hst (show (r,z.2) ∈ s ×ˢ t from ⟨hsub hr,hz.2⟩)).1
      have hd : HasDerivAt (fun r : ℝ => r • v) v r := by
        simpa using (hasDerivAt_id' r).smul_const v
      exact ((h.left r e.1 _ e.2).sub hd).hasDerivWithinAt
    intro r hr
    exact (hst (show (r,z.2) ∈ s ×ˢ t from ⟨hsub hr,hz.2⟩)).2.le
  change ‖u z.1 z.2 - u x z.2 - (u x y - u x y) - (z.1-x) • v‖ ≤ ε * ‖z-(x,y)‖
  rw [show u z.1 z.2 - u x z.2 - (u x y - u x y) - (z.1-x) • v = G z.1 - G x by
    unfold G;rw [sub_smul];abel]
  exact H.trans (mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_left _ _) hε.le)

theorem Horizontal.joint (h : Horizontal J K A B u) (hx : x ∈ J.inner) (hy : y ∈ K.inner)
    (hc : ContinuousAt (Function.uncurry A) (x,y)) :
    HasFDerivAt (Function.uncurry u) (differential (A x y (u x y)) (B x y (u x y))) (x,y) := by
  have hd := (h.right x hx y hy).hasFDerivAt
  have e := (h.increment hx hy hc).add (hd.comp (x,y) hasFDerivAt_snd)
  simp only [Pi.add_def,Function.comp_def,sub_add_cancel] at e
  exact e

end Frobenius
end Heat.Flows
