module

public import Heat.Helmholtz.Growth
public import Heat.Helmholtz.Curvature

@[expose] public section

/-! Normal convergence in the real ball, including the first and second
Fréchet derivatives in the same Cartesian coordinates as the original PDE. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

abbrev H2 := Point →L[ℝ] Point →L[ℝ] ℝ

def evaluateAxis (i : Fin 3) : H2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (axis i)).comp
    (ContinuousLinearMap.apply ℝ (Point →L[ℝ] ℝ) (axis i))

def traceH : H2 →L[ℝ] ℝ := evaluateAxis 0 + evaluateAxis 1 + evaluateAxis 2

variable {a : Scalar} {P : Jets} {x : Point} {R : ℝ}

lemma axis_deriv (h : DifferentiableAt ℝ a x) (i : Fin 3) :
    coordinate i a x = fderiv ℝ a x (axis i) := by
  rw [derivative_dot h,dot_axis]
  rfl

lemma axis_second (h : ContDiffAt ℝ 2 a x) (i : Fin 3) :
    coordinate i (coordinate i a) x = evaluateAxis i (fderiv ℝ (fderiv ℝ a) x) := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let E := ContinuousLinearMap.apply ℝ ℝ (axis i)
  have he : coordinate i a =ᶠ[𝓝 x] E ∘ fderiv ℝ a := by
    filter_upwards [h.eventually (by decide)] with y hy
    exact axis_deriv (hy.differentiableAt (by norm_num)) i
  have hh := (E.hasFDerivAt.comp x hd.hasFDerivAt).congr_of_eventuallyEq he
  rw [axis_deriv hh.differentiableAt,hh.fderiv]
  rfl

lemma lap_trace (h : ContDiffAt ℝ 2 a x) :
    laplacian a x = traceH (fderiv ℝ (fderiv ℝ a) x) := by
  simp only [laplacian,Pi.add_apply,axis_second h]
  rfl

variable {U : Set Point} {b c d : ℕ → ℝ}

namespace Normal
variable (h : Normal P U b c d) (ho : IsOpen U) (hc : IsPreconnected U)
include h ho hc

lemma sum_first (hx : x ∈ U) :
    HasFDerivAt P.sum (∑' n, firstD P n x) x := by
  exact hasFDerivAt_tsum_of_isPreconnected h.sb ho hc
    (f := piece P) (f' := firstD P)
    (fun n y _ => ((band_piece P n).analytic y).differentiableAt.hasFDerivAt)
    h.first hx (Summable.of_norm_bounded h.sa (fun n => h.values n x hx)) hx

lemma sum_second (hx : x ∈ U) :
    HasFDerivAt (fderiv ℝ P.sum) (∑' n, secondD P n x) x := by
  have hf (n) (y) (_ : y ∈ U) : HasFDerivAt (firstD P n) (secondD P n y) y :=
    ((band_piece P n).analytic y).fderiv.differentiableAt.hasFDerivAt
  apply (hasFDerivAt_tsum_of_isPreconnected h.sc ho hc hf h.second hx
    (Summable.of_norm_bounded h.sb fun n => h.first n x hx) hx).congr_of_eventuallyEq
  exact (ho.eventually_mem hx).mono fun _ hy => (h.sum_first ho hc hy).fderiv

lemma smooth : ContDiffOn ℝ 2 P.sum U := by
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun _ hy => (h.sum_first ho hc hy).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  rw [show (1:WithTop ℕ∞) = 0+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun _ hy => (h.sum_second ho hc hy).differentiableAt.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr ?_⟩
  have hd (n) : ContinuousOn (secondD P n) U :=
    fun y _ => ((band_piece P n).analytic y).fderiv.fderiv.continuousAt.continuousWithinAt
  exact (continuousOn_tsum hd h.sc h.second).congr fun _ hy => (h.sum_second ho hc hy).fderiv

end Normal

lemma Growth.smooth (h : Growth P R) (hx : x ∈ ball 0 R) : ContDiffAt ℝ 2 P.sum x := by
  obtain ⟨δ,hδ,b,c,d,hh⟩ := h.normal hx
  exact (hh.smooth Metric.isOpen_ball (convex_ball _ _).isPreconnected).contDiffAt
    (Metric.ball_mem_nhds _ hδ)

lemma Growth.values (h : Growth P R) (hx : x ∈ ball 0 R) :
    HasSum (fun n => piece P n x) (P.sum x) := by
  obtain ⟨δ,hδ,b,c,d,hh⟩ := h.normal hx
  exact (Summable.of_norm_bounded hh.sa (fun n => hh.values n _ (Metric.mem_ball_self hδ))).hasSum

lemma lap_piece (P : Jets) (n : ℕ) (x : Point) :
    laplacian (piece P n) x = traceH (secondD P n x) :=
  lap_trace ((band_piece P n).analytic x).contDiffAt

lemma Normal.second_summable (h : Normal P U b c d) (hx : x ∈ U) :
    Summable (fun n => secondD P n x) :=
  Summable.of_norm_bounded (E := H2) (f := fun n => secondD P n x)
    h.sc (fun n => h.second n x hx)

lemma Normal.hessians (h : Normal P U b c d) (ho : IsOpen U) (hc : IsPreconnected U)
    (hx : x ∈ U) :
    HasSum (fun n => secondD P n x) (fderiv ℝ (fderiv ℝ P.sum) x) := by
  have he := (h.sum_second ho hc hx).fderiv
  exact (congrArg (fun Q : H2 => HasSum (fun n => secondD P n x) Q) he).mpr
    (h.second_summable hx).hasSum

lemma Growth.hessians (h : Growth P R) (hx : x ∈ ball 0 R) :
    HasSum (fun n => secondD P n x) (fderiv ℝ (fderiv ℝ P.sum) x) := by
  obtain ⟨δ,hδ,b,c,d,hh⟩ := h.normal hx
  exact hh.hessians Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self hδ)

lemma trace_sum {F : ℕ → H2} {A : H2} (h : HasSum F A) :
    HasSum (fun n => traceH (F n)) (traceH A) :=
  traceH.hasSum h

lemma Growth.laps (h : Growth P R) (hx : x ∈ ball 0 R) :
    HasSum (fun n => laplacian (piece P n) x) (laplacian P.sum x) := by
  rw [lap_trace (h.smooth hx)]
  simp only [lap_piece]
  exact trace_sum (h.hessians hx)

end Heat.Helmholtz.Taylor
