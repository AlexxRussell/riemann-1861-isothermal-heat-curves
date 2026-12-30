module

public import Heat.Flows.HeatKernel
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open MeasureTheory

variable {f g : Scalar}

lemma partial_eq (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    coordinate i f = fun x => fderiv ℝ f x (Pi.single i 1) :=
  funext fun x => (partial_formula (hf.differentiable (by decide)) i x).deriv

lemma partial_cont (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (coordinate i f) := by
  rw [partial_eq hf]
  exact (show ContDiff ℝ 0 (fun x => fderiv ℝ f x (Pi.single i 1)) from
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous

lemma partial_support (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (coordinate i f) := by
  rw [partial_eq hf]
  exact hc.fderiv_apply ℝ _

lemma product_int (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport f) :
    Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport (hc.mul_right (f' := g))

lemma by_parts (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (i : Fin 3) :
    (∫ x, f x * coordinate i g x) = - ∫ x, coordinate i f x * g x := by
  have h₁ := product_int (partial_cont hf i) hg.continuous (partial_support hf hc i)
  have h₂ := product_int hf.continuous (partial_cont hg i) hc
  rw [partial_eq hf] at h₁
  rw [partial_eq hg] at h₂
  rw [partial_eq hf,partial_eq hg]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂
    (product_int hf.continuous hg.continuous hc)
    (fun x _ => hf.differentiable (by decide) x)
    (fun x _ => hg.differentiable (by decide) x)

lemma lap_sum (g : Scalar) (x : Point) :
    laplacian g x = ∑ i, coordinate i (coordinate i g) x := by
  simp only [laplacian,Fin.sum_univ_three,Pi.add_apply]

lemma lap_cont (hf : ContDiff ℝ 2 f) : Continuous (laplacian f) := by
  simp_rw [funext (lap_sum f)]
  exact continuous_finsetSum _ (fun i _ => partial_cont (partial_smooth hf i) _)

lemma lap_support (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    HasCompactSupport (laplacian f) := by
  have hh (i) := partial_support (partial_smooth hf i)
    (partial_support (hf.of_le (by decide)) hc i) i
  exact ((hh 0).add (hh 1)).add (hh 2)

theorem green (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 2 g) :
    (∫ x, laplacian f x * g x) = ∫ x, f x * laplacian g x := by
  simp only [lap_sum,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [by_parts (hf.of_le (by decide)) hc (partial_smooth hg i),
      by_parts (partial_smooth hf i) (partial_support (hf.of_le (by decide)) hc i)
        (hg.of_le (by decide)),neg_neg]
  · exact fun i _ => product_int hf.continuous (partial_cont (partial_smooth hg i) i) hc
  · exact fun i _ => product_int (partial_cont (partial_smooth hf i) i) hg.continuous
      (partial_support (partial_smooth hf i) (partial_support (hf.of_le (by decide)) hc i) i)

end Thermal
end Heat.Flows
