module

public import Heat.Flows.FixedProjection
public import Heat.Flows.SnapshotSign
public import Heat.Flows.AnalyticProfile

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

variable {f g : Scalar} {F : Labels → Labels}

lemma derivative (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) :
    fderiv ℝ (pair a b) p = (projection a b p : Point → Labels) := by
  have hd := (pair_diff (ha.differentiableAt (by decide)) (hb.differentiableAt (by decide))).hasFDerivAt
  have h (i : Fin 2) (v : Point) :
      fderiv ℝ (fun x => pair a b x i) p v = fderiv ℝ (pair a b) p v i := by
    have hi := ((hasFDerivAt_apply (𝕜 := ℝ) i (pair a b p)).comp p hd).fderiv
    simp only [Function.comp_def] at hi
    exact congrArg (fun L : Point →L[ℝ] ℝ => L v) hi
  funext v i
  rw [←h i]
  fin_cases i
  · exact derivative_dot (ha.differentiableAt (by decide)) v
  · exact derivative_dot (hb.differentiableAt (by decide)) v

lemma inverse (h : Chart B a b) (hp : p ∈ B)
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (hr : regular f g p)
    (hF : ContDiffAt ℝ 2 F (pair a b p)) (he : pair f g =ᶠ[𝓝 p] F ∘ pair a b) :
    ∃ e : OpenPartialHomeomorph Labels Labels, (e : Labels → Labels) = F ∧
      pair a b p ∈ e.source := by
  let L := fderiv ℝ F (pair a b p)
  have hd := hF.differentiableAt (by decide)
  have hh := (he.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp p hd
    (pair_diff ((h.left _ hp).differentiableAt (by decide))
      ((h.right _ hp).differentiableAt (by decide))))
  have hs : Function.Surjective L.toLinearMap := by
    intro y
    obtain ⟨d,hy⟩ := onto hr y
    refine ⟨fderiv ℝ (pair a b) p d,?_⟩
    change (L.comp (fderiv ℝ (pair a b) p)) d = y
    unfold L
    rw [←hh]
    exact (congrFun (derivative hf hg) d).trans hy
  let A := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hs))
    (LinearMap.range_eq_top.mpr hs)
  have hA : HasFDerivAt F (A : Labels →L[ℝ] Labels) (pair a b p) := hd.hasFDerivAt
  exact ⟨hF.toOpenPartialHomeomorph F hA (by decide),rfl,
    hF.mem_toOpenPartialHomeomorph_source hA (by decide)⟩

end Fixed
end Heat.Flows
