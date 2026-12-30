module

public import Heat.Flows.LocalMotionDerivative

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

/-- Time slices of a classical heat field remain classical after a
rigid change of variables, including joint continuity of the derivatives. -/
theorem classical (hB : IsOpen B) (hI : IsOpen I) (h : ClassicalOn B I u) :
    ClassicalOn (R.act ⁻¹' B) I (fun s => u s ∘ R.act) := by
  let φ : ℝ × Point → ℝ × Point := fun z => (z.1,R.act z.2)
  have hc : Continuous φ := continuous_fst.prodMk (R.cont.comp continuous_snd)
  have ha := h.spatial_analytic hB hI
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht x hx
    refine ⟨((ha _ ht _ hx).comp (R.analytic x)).contDiffAt,?_⟩
    rw [R.lap_at (ha _ ht _ hx)]
    exact (h.heat t ht _ hx).2
  · intro t ht x hx
    exact ContinuousAt.comp (f := φ) (x := (t,x)) (h.field t ht _ hx) hc.continuousAt
  · intro t ht x hx i
    have hg : ContinuousAt (fun z : ℝ × Point => gradient (u z.1) z.2) (φ (t,x)) :=
      continuousAt_pi.mpr (h.grad t ht _ hx)
    have hv : ContinuousAt (fun z : ℝ × Point => (R.Oᵀ *ᵥ gradient (u z.1) (R.act z.2)) i)
        (t,x) := continuousAt_pi.mp
          ((Vec.smooth_mul R.Oᵀ (contDiff_id (n := 0) (𝕜 := ℝ))).continuous.continuousAt.comp
            (hg.comp (x := (t,x)) hc.continuousAt)) i
    apply hv.congr
    filter_upwards [hc.continuousAt.eventually
      ((hI.prod hB).eventually_mem (show φ (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩))] with z hz
    exact congrFun (R.grad_at (ha _ hz.1 _ hz.2).differentiableAt).symm i
  · intro t ht x hx
    have hv : ContinuousAt (fun z : ℝ × Point => laplacian (u z.1) (R.act z.2)) (t,x) :=
      ContinuousAt.comp (f := φ) (x := (t,x)) (h.lap t ht _ hx) hc.continuousAt
    apply hv.congr
    filter_upwards [hc.continuousAt.eventually
      ((hI.prod hB).eventually_mem (show φ (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩))] with z hz
    exact (R.lap_at (ha _ hz.1 _ hz.2)).symm

end Quadratic.Motion
end Heat.Flows
