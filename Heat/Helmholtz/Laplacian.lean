module

public import Heat.Flows.Reduction
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! A fourth coordinate turns a Helmholtz mode into a harmonic function.
Use the standard coordinate directions and the Lebesgue measure on their
product, independently of the choice of equivalent norm. -/

noncomputable section
namespace Heat.Helmholtz.Reg
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


abbrev E := Fin 4 → ℝ
abbrev Field := E → ℝ

def axis (i : Fin 4) : E := Pi.single i 1
def part (i : Fin 4) (f : Field) : Field := fun x => fderiv ℝ f x (axis i)
def lap (f : Field) : Field := fun x => ∑ i, part i (part i f) x

variable {f g : Field} {p : E}

lemma part_line (hf : DifferentiableAt ℝ f p) (i : Fin 4) :
    HasDerivAt (fun t => f (Function.update p i t)) (part i f p) (p i) := by
  have h : DifferentiableAt ℝ f (Function.update p i (p i)) := by simpa
  have hd := h.hasFDerivAt.comp_hasDerivAt (p i) (hasDerivAt_update p i (p i))
  simpa only [Function.update_eq_self,Function.comp_def,part,axis] using hd

lemma part_congr (he : f =ᶠ[𝓝 p] g) (i : Fin 4) : part i f p = part i g p := by
  rw [part,part,he.fderiv_eq]

lemma lap_congr (he : f =ᶠ[𝓝 p] g) : lap f p = lap g p := by
  refine Finset.sum_congr rfl fun i _ => part_congr ?_ _
  filter_upwards [eventually_eventually_nhds.mpr he] with x hx
  exact part_congr hx i

lemma part_smooth (hf : ContDiff ℝ 2 f) (i : Fin 4) : ContDiff ℝ 1 (part i f) :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

lemma part_continuous (hf : ContDiff ℝ 1 f) (i : Fin 4) : Continuous (part i f) :=
  (show ContDiff ℝ 0 (part i f) from
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous

lemma part_compact (hf : HasCompactSupport f) (i : Fin 4) : HasCompactSupport (part i f) :=
  hf.fderiv_apply ℝ (axis i)

lemma lap_continuous (hf : ContDiff ℝ 2 f) : Continuous (lap f) :=
  continuous_finsetSum _ (fun i _ => part_continuous (part_smooth hf i) i)

lemma lap_compact (hf : HasCompactSupport f) : HasCompactSupport (lap f) := by
  unfold lap
  simp only [Fin.sum_univ_four]
  exact (((part_compact (part_compact hf 0) 0).add
    (part_compact (part_compact hf 1) 1)).add (part_compact (part_compact hf 2) 2)).add
    (part_compact (part_compact hf 3) 3)

lemma product_integrable (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport f) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport (hc.mul_right (f' := g))

lemma first_parts (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (i : Fin 4) :
    (∫ x, f x * part i g x) = -∫ x, part i f x * g x := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := axis i)
    (product_integrable (part_continuous hf i) hg.continuous (part_compact hc i))
    (product_integrable hf.continuous (part_continuous hg i) hc)
    (product_integrable hf.continuous hg.continuous hc)
    (fun x _ => hf.differentiable (by decide) x)
    (fun x _ => hg.differentiable (by decide) x)

theorem green (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 2 g) :
    (∫ x, lap f x * g x) = ∫ x, f x * lap g x := by
  simp only [lap,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [first_parts (hf.of_le (by decide)) hc (part_smooth hg i),
      first_parts (part_smooth hf i) (part_compact hc i) (hg.of_le (by decide)),neg_neg]
  · exact fun i _ => product_integrable hf.continuous (part_continuous (part_smooth hg i) i) hc
  · exact fun i _ => product_integrable (part_continuous (part_smooth hf i) i)
      hg.continuous (part_compact (part_compact hc i) i)

/-- A compactly supported C² extension agreeing with the germ. -/
lemma localize (hf : ContDiffAt ℝ 2 f p) :
    ∃ F : Field, ContDiff ℝ 2 F ∧ HasCompactSupport F ∧ F =ᶠ[𝓝 p] f := by
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.eventually (by decide))
  let b : ContDiffBump p := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  refine ⟨fun x => b x * f x,?_,b.hasCompactSupport.mul_right (f' := f),?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (b : E → ℝ)
    · rw [b.tsupport_eq] at hx
      have hb : ContDiff ℝ 2 (b : E → ℝ) := b.contDiff (n := 2)
      exact hb.contDiffAt.mul (hsub hx)
    · apply (show ContDiffAt ℝ 2 (fun _ : E => (0:ℝ)) x from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      rw [hz,Pi.zero_apply,zero_mul]
  · filter_upwards [b.eventuallyEq_one] with z hz
    rw [hz,Pi.one_apply,one_mul]

lemma away_lap (hf : ∀ᶠ x in 𝓝 p, lap f x = 0) (he : g =ᶠ[𝓝 p] f) :
    p ∉ tsupport (lap g) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [hf,eventually_eventually_nhds.mpr he] with x hx he'
  exact (lap_congr he').trans hx

end Heat.Helmholtz.Reg
