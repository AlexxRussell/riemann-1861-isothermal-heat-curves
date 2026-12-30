module

public import Heat.Flows.HolPrimitive

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}


/-- A single-valued complex heat profile on the actual complex image.
Only the space variable is required to be analytic. -/
structure ComplexHeat (V : Set ℂ) (I : Set ℝ) (c u : ℝ) (G : ℝ → ℂ → ℂ) : Prop where
  hol : ∀ t ∈ I, AnalyticOnNhd ℂ (G t) V
  time : ∀ t ∈ I, ∀ w ∈ V, HasDerivAt (fun s => G s w) (L c u (G t) w) t
  joint : ∀ t ∈ I, ∀ w ∈ V, ContDiffAt ℝ ∞ (Function.uncurry G) (t,w)

def lift (F : Profile) (h : Space → ℝ) (t : ℝ) := join (F t) (fun z => h (t,z))

@[simp] theorem re_lift (F : Profile) (h : Space → ℝ) (t : ℝ) :
    realPart (lift F h t) = F t := real_join _ _

@[simp] theorem im_lift (F : Profile) (h : Space → ℝ) (t : ℝ) :
    imagPart (lift F h t) = fun z => h (t,z) := imag_join _ _

lemma lift_hol (ho : IsOpen U) (hf : Good U I F)
    (hh : Primitive U I c u F h) (ht : t ∈ I) :
    AnalyticOnNhd ℂ (lift F h t) (coords '' U) := by
  intro w hw
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(coords.isOpenMap U ho).mem_nhds hw] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨hd,hc⟩ := hh.spatial ht hz
  exact (holomorphic (hf.spatial _ ht _ hz).differentiableAt hd hc).differentiableAt

lemma components (c u : ℝ) (ha : AnalyticAt ℂ j (coords z)) :
    (L c u j (coords z)).re = R c u (realPart j) z ∧
    (L c u j (coords z)).im = J c u (realPart j) z := by
  rw [← field_L c u ha]
  exact field_parts c u (real_analytic ha) (real_harmonic ha)

lemma lift_time (ho : IsOpen U) (hf : Good U I F)
    (he : RealHeat U I c u F) (hh : Primitive U I c u F h)
    (ht : t ∈ I) (hz : z ∈ U) :
    HasDerivAt (fun s => lift F h s (coords z)) (L c u (lift F h t) (coords z)) t := by
  have hh' := lift_hol ho hf hh ht _ (mem_image_of_mem _ hz)
  obtain ⟨hr,hj⟩ := components c u hh'
  rw [re_lift] at hr hj
  have hd := (he _ ht _ hz).2.ofReal_comp.add ((hh.time ht hz).ofReal_comp.mul_const Complex.I)
  simp only [lift,join,coords.symm_apply_apply]
  apply hd.congr_deriv
  rw [← hr,← hj,Complex.re_add_im]
  rfl

lemma lift_joint (ho : IsOpen U) (hi : IsOpen I) (hf : Good U I F)
    (hh : Primitive U I c u F h) (ht : t ∈ I) (hz : z ∈ U) :
    ContDiffAt ℝ ∞ (Function.uncurry (lift F h)) (t,coords z) := by
  let P := fun p : ℝ × ℂ => (p.1,coords.symm p.2)
  have hp : ContDiffAt ℝ ∞ P (t,coords z) :=
    contDiffAt_fst.prodMk (coords.symm.contDiff.contDiffAt.comp (t,coords z) contDiffAt_snd)
  have ha : ContDiffAt ℝ ∞ (Function.uncurry F) (P (t,coords z)) := by
    simpa [P] using hf.joint _ ht _ hz
  have hb : ContDiffAt ℝ ∞ h (P (t,coords z)) := by
    simpa [P] using (hh.smooth ho hi hf).contDiffAt
      ((hi.prod ho).mem_nhds (show (t,z) ∈ I ×ˢ U from ⟨ht,hz⟩))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (ha.comp _ hp)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hb.comp _ hp)).mul contDiffAt_const)

end Hol
end Heat.Flows
