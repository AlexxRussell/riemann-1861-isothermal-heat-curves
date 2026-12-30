module

public import Heat.Flows.HeatSmooth
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


open Thermal
open scoped ContDiff
variable {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar} {t : ℝ} {x : Point}


/-- The time increment is taken at the new spatial point. Continuity
of the Laplacian on the product makes its linearization uniform there. -/
lemma ClassicalOn.time_increment (h : ClassicalOn B I u) (ho : IsOpen B)
    (hi : IsOpen I) (ht : t ∈ I) (hx : x ∈ B) :
    HasFDerivAt (fun z : ℝ × Point => u z.1 z.2 - u t z.2)
      (laplacian (u t) x • ContinuousLinearMap.fst ℝ ℝ Point) (t,x) := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let d := laplacian (u t) x
  have he : ∀ᶠ z : ℝ × Point in 𝓝 (t,x), z ∈ I ×ˢ B ∧
      ‖laplacian (u z.1) z.2 - d‖ < ε := by
    filter_upwards [(hi.prod ho).mem_nhds (show (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩),
      (h.lap t ht x hx).eventually (Metric.ball_mem_nhds d hε)] with z hz hz'
    exact ⟨hz,by simpa only [Metric.mem_ball,dist_eq_norm] using hz'⟩
  obtain ⟨s,hs,v,hv,hsv⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds t hδ) hv] with z hz
  let G := fun r : ℝ => u r z.2 - d*r
  have H : ‖G z.1 - G t‖ ≤ ε * ‖z.1 - t‖ := by
    apply (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun r => laplacian (u r) z.2 - d) _ _ (Metric.mem_ball_self hδ) hz.1
    · intro r hr
      have e := (hsv (show (r,z.2) ∈ s ×ˢ v from ⟨hsub hr,hz.2⟩)).1
      have hd : HasDerivAt (fun r : ℝ => d*r) d r := by
        simpa using (hasDerivAt_id' r).const_mul d
      exact ((h.heat r e.1 _ e.2).2.sub hd).hasDerivWithinAt
    intro r hr
    exact (hsv (show (r,z.2) ∈ s ×ˢ v from ⟨hsub hr,hz.2⟩)).2.le
  change ‖u z.1 z.2 - u t z.2 - (u t x - u t x) - d*(z.1-t)‖ ≤ ε * ‖z-(t,x)‖
  rw [show u z.1 z.2 - u t z.2 - (u t x - u t x) - d*(z.1-t) = G z.1 - G t by
    unfold G;ring]
  exact H.trans (mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_left _ _) hε.le)

lemma ClassicalOn.joint_derivative (h : ClassicalOn B I u) (ho : IsOpen B)
    (hi : IsOpen I) (ht : t ∈ I) (hx : x ∈ B) :
    HasFDerivAt (Function.uncurry u) (laplacian (u t) x • ContinuousLinearMap.fst ℝ ℝ Point +
      (fderiv ℝ (u t) x).comp (ContinuousLinearMap.snd ℝ ℝ Point)) (t,x) := by
  have hd := ((h.heat t ht x hx).1.differentiableAt (by decide)).hasFDerivAt
  have e := (h.time_increment ho hi ht hx).add (hd.comp (t,x) hasFDerivAt_snd)
  simp only [Pi.add_def,Function.comp_def,sub_add_cancel] at e
  exact e


end Heat.Flows
