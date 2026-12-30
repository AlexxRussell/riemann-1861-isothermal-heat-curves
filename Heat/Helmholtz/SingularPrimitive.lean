module

public import Heat.Helmholtz.SingularCenter
public import Heat.Helmholtz.EnvelopeScalar
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-! A real analytic germ in one variable has a real analytic primitive with the same local radius. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}
  {ρ τ : germs p}

open scoped NNReal ENNReal

namespace Integral

abbrev Series := FormalMultilinearSeries ℝ ℝ ℝ

def coefficients (P : Series) : ℕ → ℝ
  | 0 => 0
  | n+1 => P.coeff n / (n+1 : ℝ)

def series (P : Series) : Series := FormalMultilinearSeries.ofScalars ℝ (coefficients P)

lemma coeff (P : Series) (n : ℕ) :
    (n+1) • (series P).coeff (n+1) = P.coeff n := by
  rw [series,FormalMultilinearSeries.coeff_ofScalars,coefficients,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,mul_div_cancel₀ _ (by positivity)]

lemma bound (P : Series) (n : ℕ) : ‖series P (n+1)‖ ≤ ‖P n‖ := by
  rw [series,FormalMultilinearSeries.ofScalars_norm,coefficients,norm_div,
    FormalMultilinearSeries.norm_apply_eq_norm_coef,Real.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
  exact div_le_self (norm_nonneg _) (by simp)

lemma radius (P : Series) : P.radius ≤ (series P).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  obtain ⟨C,hC,hb⟩ := P.norm_mul_pow_le_of_lt_radius hr
  apply (series P).le_radius_of_bound (C * r)
  intro n
  cases n with
  | zero =>
    rw [series,FormalMultilinearSeries.ofScalars_norm,coefficients,norm_zero,zero_mul]
    positivity
  | succ n =>
    rw [pow_succ,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (bound P n) (by positivity)).trans (hb n)) (by positivity)

theorem primitive {F : ℝ → ℝ} {x : ℝ} (h : AnalyticAt ℝ F x) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G x ∧ ∀ᶠ y in 𝓝 x, HasDerivAt G (F y) y := by
  obtain ⟨P,hP⟩ := h
  have hp := hP.radius_pos.trans_le (radius P)
  have hQ : AnalyticAt ℝ (series P).sum (x-x) := by
    rw [sub_self]
    exact ((series P).hasFPowerSeriesOnBall hp).analyticAt
  refine ⟨fun y => (series P).sum (y-x),hQ.comp (f:=fun y => y-x) (analyticAt_id.sub analyticAt_const),?_⟩
  have ht : Tendsto (fun y : ℝ => y-x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show ContinuousAt (fun y : ℝ => y-x) x by fun_prop).tendsto
  filter_upwards [hP.eventually_hasSum_sub,ht (Metric.eball_mem_nhds 0 hp)] with y hy hn
  have he : ‖y-x‖ₑ < (series P).radius := by simpa [Metric.mem_eball] using hn
  have hd := ((series P).hasDerivAt_sum he).comp y ((hasDerivAt_id' y).sub_const x)
  simp only [coeff,mul_one] at hd
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] at hy
  rw [← hy.tsum_eq]
  exact hd

end Integral

end Heat.Helmholtz.Singular
