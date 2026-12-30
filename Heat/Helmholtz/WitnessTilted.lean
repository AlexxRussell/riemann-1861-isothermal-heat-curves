module

public import Heat.Helmholtz.WitnessConeODE

@[expose] public section

/-! Tilted-cylinder Class 4 (rank-two) witness realizing the hyperbolic Branch 89
of Remark `rem:m2-dag-examples`: Φ_μ = cosh(√μ z) + I_0(√μ ρ_t) with
ρ_t = √(x^2 + (4y/5 + 3z/5)^2). In (z, ρ_t) labels, G = [[1, t], [t, 1]] has
constant hyperbolic direction D = [[0, 1], [1, 0]] with discriminant -1 < 0. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Tilted

def u (p : Point) : ℝ := p 2
def w (p : Point) : ℝ := (4 / 5 : ℝ) * p 1 + (3 / 5 : ℝ) * p 2
def v (p : Point) : ℝ := p 0 ^ 2 + w p ^ 2
def rho (p : Point) : ℝ := √(v p)
def tParam (p : Point) : ℝ := (3 / 5 : ℝ) * w p / rho p

def mode (μ : ℝ) (p : Point) : ℝ :=
  Real.cosh (√μ * u p) + DistanceCone.profile μ (v p)

private lemma hasDerivAt_cosh_mul (a z : ℝ) :
    HasDerivAt (fun t => Real.cosh (a * t)) (a * Real.sinh (a * z)) z := by
  have he : (fun t : ℝ => Real.cosh (a * t)) = fun t => (Real.exp (a * t) + Real.exp (-(a * t))) / 2 :=
    funext fun t => Real.cosh_eq (a * t)
  rw [he, Real.sinh_eq]
  have h1 := ((hasDerivAt_id' z).const_mul a).exp
  have h2 := (((hasDerivAt_id' z).const_mul a).neg).exp
  exact ((h1.add h2).div_const 2).congr_deriv (by simp only [Pi.neg_apply]; ring)

private lemma hasDerivAt_sinh_mul (a z : ℝ) :
    HasDerivAt (fun t => Real.sinh (a * t)) (a * Real.cosh (a * z)) z := by
  have he : (fun t : ℝ => Real.sinh (a * t)) = fun t => (Real.exp (a * t) - Real.exp (-(a * t))) / 2 :=
    funext fun t => Real.sinh_eq (a * t)
  rw [he, Real.cosh_eq]
  have h1 := ((hasDerivAt_id' z).const_mul a).exp
  have h2 := (((hasDerivAt_id' z).const_mul a).neg).exp
  exact ((h1.sub h2).div_const 2).congr_deriv (by simp only [Pi.neg_apply]; ring)

private lemma contDiffAt_cosh_mul (a z : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ => Real.cosh (a * t)) z := by
  rw [show (fun t : ℝ => Real.cosh (a * t)) = fun t => (Real.exp (a * t) + Real.exp (-(a * t))) / 2
    from funext fun t => Real.cosh_eq (a * t)]
  fun_prop

private lemma analyticAt_sinh_mul (a z : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => Real.sinh (a * t)) z := by
  rw [show (fun t : ℝ => Real.sinh (a * t)) = fun t => (Real.exp (a * t) - Real.exp (-(a * t))) / 2
    from funext fun t => Real.sinh_eq (a * t)]
  have h1 : AnalyticAt ℝ (fun t : ℝ => a * t) z := analyticAt_const.mul analyticAt_id
  exact (h1.rexp.sub h1.neg.rexp).div_const (c := (2 : ℝ))

private lemma analyticAt_cosh_mul (a z : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => Real.cosh (a * t)) z := by
  rw [show (fun t : ℝ => Real.cosh (a * t)) = fun t => (Real.exp (a * t) + Real.exp (-(a * t))) / 2
    from funext fun t => Real.cosh_eq (a * t)]
  have h1 : AnalyticAt ℝ (fun t : ℝ => a * t) z := analyticAt_const.mul analyticAt_id
  exact (h1.rexp.add h1.neg.rexp).div_const (c := (2 : ℝ))

lemma smooth_u (p : Point) : ContDiffAt ℝ 2 u p := by unfold u; fun_prop
lemma smooth_v (p : Point) : ContDiffAt ℝ 2 v p := by unfold v w; fun_prop
lemma analytic_u (p : Point) : AnalyticAt ℝ u p := anaCoord analyticAt_id 2
lemma analytic_v (p : Point) : AnalyticAt ℝ v p :=
  ((anaCoord analyticAt_id 0).pow 2).add
    (((analyticAt_const.mul (anaCoord analyticAt_id 1)).add
      (analyticAt_const.mul (anaCoord analyticAt_id 2))).pow 2)

lemma smooth_rho {p : Point} (hv : 0 < v p) : ContDiffAt ℝ 2 rho p :=
  (smooth_v p).sqrt hv.ne'

lemma partials_u : Partials u (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [u, Function.update] <;> compute_derivative

lemma partials_v :
    Partials v (fun p => 2 * p 0) (fun p => (8 / 5 : ℝ) * w p) (fun p => (6 / 5 : ℝ) * w p) := by
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [v, w, Function.update] <;> compute_derivative

lemma norm_u (p : Point) : gradient u p ⬝ᵥ gradient u p = 1 := by
  rw [partials_u.grad, dot₃]; simp

lemma norm_v (p : Point) : gradient v p ⬝ᵥ gradient v p = 4 * v p := by
  rw [partials_v.grad, dot₃]; simp only [Matrix.cons_val, v]; ring

lemma uv (p : Point) : gradient u p ⬝ᵥ gradient v p = (6 / 5 : ℝ) * w p := by
  rw [partials_u.grad, partials_v.grad, dot₃]; simp

lemma lap_u (p : Point) : laplacian u p = 0 := by
  rw [partials_u.trace (x := p) (r := 0) (s := 0) (t := 0)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)]
  ring

lemma lap_v (p : Point) : laplacian v p = 4 := by
  rw [partials_v.trace (x := p) (r := 2) (s := 32 / 25) (t := 18 / 25)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [w, Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [w, Function.update]; compute_derivative)]
  norm_num

lemma grad_rho {p : Point} (hv : 0 < v p) :
    gradient rho p = (1 / (2 * rho p)) • gradient v p := by
  have he : (fun x => rho x ^ 2) = v := funext fun x => sq_sqrt (by unfold v; positivity)
  have hr : 0 < rho p := sqrt_pos.mpr hv
  funext i
  have h := congrFun (congrArg (fun f => gradient f p) he) i
  change coordinate i (fun x => rho x ^ 2) p = gradient v p i at h
  change coordinate i (fun x => rho x ^ 2) p = gradient v p i at h
  rw [Heat.Weighted.coord_square (smooth_rho hv) i] at h
  change 2 * rho p * gradient rho p i = gradient v p i at h
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hr.ne']
  linarith

lemma gram_urho {p : Point} (hv : 0 < v p) :
    Flows.gram u rho p = ![1, 0, 1] + tParam p • ![0, 1, 0] := by
  have hr : 0 < rho p := sqrt_pos.mpr hv
  rw [Flows.gram, norm_u p, grad_rho hv, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, uv p, norm_v p]
  have hrsq : rho p ^ 2 = v p := sq_sqrt hv.le
  funext i
  fin_cases i
  · simp
  · simp [tParam]; field_simp [hr.ne']; ring
  · simp; field_simp [hr.ne']; linarith

lemma hyperbolic_dir :
    Bivariate.discriminant (![0, 1, 0] : Point) < 0 := by
  norm_num [Bivariate.discriminant]

lemma regular_urho {p : Point} (hx : p 0 ≠ 0) (hv : 0 < v p) : regular u rho p := by
  have hr : 0 < rho p := sqrt_pos.mpr hv
  intro he
  have h1 := congrFun he 1
  rw [grad_rho hv, map_smul, partials_u.grad, partials_v.grad, cross_apply] at h1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Pi.zero_apply] at h1
  have : 2 * p 0 / (2 * rho p) = 0 := by field_simp [hr.ne'] at h1 ⊢; linarith
  have : p 0 = 0 := by
    have := (div_eq_zero_iff.mp this).resolve_right (mul_ne_zero two_ne_zero hr.ne')
    linarith
  exact hx this

lemma regular_uv {p : Point} (hx : p 0 ≠ 0) : regular u v p := by
  intro he
  have h1 := congrFun he 1
  rw [partials_u.grad, partials_v.grad, cross_apply] at h1
  simp only [Matrix.cons_val, Pi.zero_apply] at h1
  exact hx (by linarith)

lemma smooth_mode (μ : ℝ) (p : Point) : ContDiffAt ℝ 2 (mode μ) p :=
  ((contDiffAt_cosh_mul √μ (u p)).comp p (smooth_u p)).add
    ((DistanceCone.smooth_profile μ (v p)).comp p (smooth_v p))

lemma analytic_mode (μ : ℝ) (p : Point) : AnalyticAt ℝ (mode μ) p :=
  ((analyticAt_cosh_mul √μ (u p)).comp (analytic_u p)).add
    ((DistanceCone.analytic_profile μ (v p)).comp (analytic_v p))

lemma grad_mode (μ : ℝ) (p : Point) :
    gradient (mode μ) p =
      (√μ * Real.sinh (√μ * u p)) • gradient u p +
      deriv (DistanceCone.profile μ) (v p) • gradient v p := by
  have h1 : DifferentiableAt ℝ ((fun z : ℝ => Real.cosh (√μ * z)) ∘ u) p :=
    ((contDiffAt_cosh_mul √μ (u p)).comp p (smooth_u p)).differentiableAt (by decide)
  have h2 : DifferentiableAt ℝ (DistanceCone.profile μ ∘ v) p :=
    ((DistanceCone.smooth_profile μ (v p)).comp p (smooth_v p)).differentiableAt (by decide)
  change gradient (fun x => ((fun z : ℝ => Real.cosh (√μ * z)) ∘ u) x +
    (DistanceCone.profile μ ∘ v) x) p = _
  rw [Heat.Weighted.grad_add h1 h2,
    Heat.Weighted.grad_scalar ((smooth_u p).differentiableAt (by decide))
      (hasDerivAt_cosh_mul √μ (u p)).differentiableAt,
    Heat.Weighted.grad_scalar ((smooth_v p).differentiableAt (by decide))
      ((DistanceCone.smooth_profile μ (v p)).differentiableAt (by decide)),
    (hasDerivAt_cosh_mul √μ (u p)).deriv]

lemma eigen_mode {μ : ℝ} (hμ : 0 ≤ μ) (B : Set Point) : EigenOn B (mode μ) μ := by
  refine ⟨fun p _ => (smooth_mode μ p).contDiffWithinAt, fun p _ => ?_⟩
  have hcs := contDiffAt_cosh_mul √μ (u p)
  have hc1 : ContDiffAt ℝ 2 ((fun z : ℝ => Real.cosh (√μ * z)) ∘ u) p := hcs.comp p (smooth_u p)
  have hf1 : ContDiffAt ℝ 2 (DistanceCone.profile μ ∘ v) p :=
    (DistanceCone.smooth_profile μ (v p)).comp p (smooth_v p)
  have hd1 : deriv (fun z : ℝ => Real.cosh (√μ * z)) =
      fun z => √μ * Real.sinh (√μ * z) :=
    funext fun z => (hasDerivAt_cosh_mul √μ z).deriv
  have hd2 : deriv (deriv (fun z : ℝ => Real.cosh (√μ * z))) (u p) =
      μ * Real.cosh (√μ * u p) := by
    rw [hd1, ((hasDerivAt_sinh_mul √μ (u p)).const_mul √μ).deriv]
    calc √μ * (√μ * Real.cosh (√μ * u p))
        = (√μ * √μ) * Real.cosh (√μ * u p) := by ring
      _ = μ * Real.cosh (√μ * u p) := by rw [Real.mul_self_sqrt hμ]
  change laplacian (fun x => ((fun z : ℝ => Real.cosh (√μ * z)) ∘ u) x +
    (DistanceCone.profile μ ∘ v) x) p = _
  rw [Heat.Weighted.lap_add hc1 hf1,
    Heat.Weighted.lap_scalar (smooth_u p) hcs,
    Heat.Weighted.lap_scalar (smooth_v p) (DistanceCone.smooth_profile μ (v p)),
    norm_u p, lap_u p, norm_v p, lap_v p, hd2]
  have hode := DistanceCone.ode_profile μ (v p)
  unfold mode
  linarith

def jac (μ ν : ℝ) (p : Point) : ℝ :=
  √μ * Real.sinh (√μ * u p) * deriv (DistanceCone.profile ν) (v p) -
  deriv (DistanceCone.profile μ) (v p) * (√ν * Real.sinh (√ν * u p))

lemma regular_modes {μ ν : ℝ} {p : Point} (hx : p 0 ≠ 0) :
    regular (mode μ) (mode ν) p ↔ jac μ ν p ≠ 0 := by
  rw [regular_transform (grad_mode μ p) (grad_mode ν p), and_iff_left (regular_uv hx)]
  rfl

lemma plane_modes_of_regular {μ ν σ : ℝ} {p : Point} (hx : p 0 ≠ 0) (hj : jac μ ν p ≠ 0) :
    planeRank (mode μ) (mode ν) (mode σ) p := by
  have hreg : regular (mode μ) (mode ν) p := (regular_modes hx).mpr hj
  refine plane_of_regular hreg (r := jac σ ν p / jac μ ν p) (s := jac μ σ p / jac μ ν p) ?_
  rw [grad_mode μ p, grad_mode ν p, grad_mode σ p]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : jac σ ν p / jac μ ν p * (√μ * Real.sinh (√μ * u p) * gradient u p i +
      deriv (DistanceCone.profile μ) (v p) * gradient v p i) +
    jac μ σ p / jac μ ν p * (√ν * Real.sinh (√ν * u p) * gradient u p i +
      deriv (DistanceCone.profile ν) (v p) * gradient v p i) =
    (jac σ ν p * (√μ * Real.sinh (√μ * u p) * gradient u p i +
      deriv (DistanceCone.profile μ) (v p) * gradient v p i) +
     jac μ σ p * (√ν * Real.sinh (√ν * u p) * gradient u p i +
      deriv (DistanceCone.profile ν) (v p) * gradient v p i)) / jac μ ν p := by
    ring
  rw [h1, eq_div_iff hj]
  unfold jac
  ring

lemma jac_analytic (μ ν : ℝ) (p : Point) : AnalyticAt ℝ (jac μ ν) p := by
  have hs (α : ℝ) : AnalyticAt ℝ (fun x : Point => √α * Real.sinh (√α * u x)) p :=
    analyticAt_const.mul ((analyticAt_sinh_mul √α (u p)).comp (analytic_u p))
  have hp' (α : ℝ) : AnalyticAt ℝ (fun x : Point => deriv (DistanceCone.profile α) (v x)) p := by
    rw [DistanceCone.deriv_profile]
    have hlayer : AnalyticAt ℝ (fun t : ℝ => (α / 4) * (DistanceCone.kernel 1 ((α * t / 4 : ℝ) : ℂ)).re) (v p) :=
      analyticAt_const.mul (DistanceCone.analytic_layer 1 α (v p))
    exact hlayer.comp (analytic_v p)
  exact ((hs μ).mul (hp' ν)).sub ((hp' μ).mul (hs ν))

lemma jac_exists_ne {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hmn : μ ≠ ν) :
    ∃ p : Point, jac μ ν p ≠ 0 := by
  let g : ℝ → ℝ := fun t => μ * deriv (DistanceCone.profile ν) t -
    ν * deriv (DistanceCone.profile μ) t
  have hg_zero : g 0 = 0 := by
    simp only [g, DistanceCone.deriv_profile_zero]
    ring
  have hdp2 (α : ℝ) : deriv (deriv (DistanceCone.profile α)) 0 = α ^ 2 / 32 := by
    rw [DistanceCone.deriv_deriv_profile]
    simp [DistanceCone.kernel_zero]
    ring
  have hg_deriv : HasDerivAt g (μ * ν * (ν - μ) / 32) 0 := by
    have hd_layer (α : ℝ) : HasDerivAt (deriv (DistanceCone.profile α)) (α ^ 2 / 32) 0 := by
      have ha : DifferentiableAt ℝ (deriv (DistanceCone.profile α)) 0 := by
        rw [DistanceCone.deriv_profile]
        exact (analyticAt_const.mul (DistanceCone.analytic_layer 1 α 0)).differentiableAt
      exact hdp2 α ▸ ha.hasDerivAt
    exact (((hd_layer ν).const_mul μ).sub ((hd_layer μ).const_mul ν)).congr_deriv (by ring)
  have hg_ne_0 : μ * ν * (ν - μ) / 32 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hμ.ne' hν.ne') (sub_ne_zero.mpr hmn.symm)) (by norm_num)
  have hg_freq : ∃ t : ℝ, 0 < t ∧ g (t ^ 2) ≠ 0 := by
    by_contra! hz
    have hsq : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x = 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have := hz √x (sqrt_pos.mpr hx)
      rwa [sq_sqrt hx.le] at this
    have heq : (fun x : ℝ => x⁻¹ * (g x - g 0)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hsq] with x hx
      simp [hx, hg_zero]
    have htend : Tendsto (fun x : ℝ => x⁻¹ * (g x - g 0)) (𝓝[>] 0) (𝓝 (μ * ν * (ν - μ) / 32)) := by
      simpa [smul_eq_mul] using hg_deriv.tendsto_slope_zero_right
    have htend0 : Tendsto (fun x : ℝ => x⁻¹ * (g x - g 0)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' heq.symm
    exact hg_ne_0 (tendsto_nhds_unique htend htend0)
  obtain ⟨t, _, hgt⟩ := hg_freq
  have hd_jac : HasDerivAt (fun s => jac μ ν ![t, 0, s]) (g (t ^ 2)) 0 := by
    have hs (α : ℝ) (hα : 0 ≤ α) : HasDerivAt (fun s : ℝ => √α * Real.sinh (√α * s)) α 0 := by
      have h := (hasDerivAt_sinh_mul √α 0).const_mul √α
      refine h.congr_deriv ?_
      simp [Real.mul_self_sqrt hα]
    have hv_eq (s : ℝ) : v ![t, 0, s] = t ^ 2 + (9 / 25 : ℝ) * s ^ 2 := by
      simp [v, w]; ring
    have hv0 : HasDerivAt (fun s : ℝ => v ![t, 0, s]) 0 0 := by
      rw [show (fun s : ℝ => v ![t, 0, s]) = fun s => t ^ 2 + (9 / 25 : ℝ) * s ^ 2
        from funext hv_eq]
      exact ((hasDerivAt_const (0 : ℝ) (t ^ 2)).add
        (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (9 / 25 : ℝ))).congr_deriv (by ring)
    have hp_d (α : ℝ) :
        HasDerivAt (fun s : ℝ => deriv (DistanceCone.profile α) (v ![t, 0, s])) 0 0 := by
      have ha : DifferentiableAt ℝ (deriv (DistanceCone.profile α)) (v ![t, 0, 0]) := by
        rw [DistanceCone.deriv_profile]
        exact (analyticAt_const.mul (DistanceCone.analytic_layer 1 α _)).differentiableAt
      have hc := HasDerivAt.comp (0 : ℝ) ha.hasDerivAt hv0
      exact hc.congr_deriv (mul_zero _)
    have hterm1 := (hs μ hμ.le).mul (hp_d ν)
    have hterm2 := (hp_d μ).mul (hs ν hν.le)
    refine ((hterm1.sub hterm2).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [jac, u]
    · simp only [g, hv_eq, zero_pow two_ne_zero, mul_zero, add_zero, zero_mul, zero_add]
      ring
  by_contra! hall
  have := hd_jac.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => hall ![t, 0, s]))
  exact hgt this

private lemma analytic_mul_exists {f g : Scalar}
    (hf : ∀ x, AnalyticAt ℝ f x) (hg : ∀ x, AnalyticAt ℝ g x)
    (h1 : ∃ x, f x ≠ 0) (h2 : ∃ x, g x ≠ 0) : ∃ x, f x * g x ≠ 0 := by
  have ho : IsOpen {x : Point | f x ≠ 0} :=
    isOpen_iff_mem_nhds.mpr fun x hx => (hf x).continuousAt.eventually_ne hx
  obtain ⟨x, hx, hgx⟩ := present hg h2 ho h1
  exact ⟨x, mul_ne_zero hx hgx⟩

lemma exists_all_regular {μ ν σ : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hσ : 0 < σ)
    (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ) {B : Set Point} (ho : IsOpen B) (hu : B.Nonempty) :
    ∃ p ∈ B, p 0 ≠ 0 ∧ 0 < v p ∧
      regular (mode μ) (mode ν) p ∧ regular (mode ν) (mode σ) p ∧ regular (mode σ) (mode μ) p := by
  let f0 : Scalar := fun x => x 0
  have hf0 : ∀ x, AnalyticAt ℝ f0 x := fun _ => anaCoord analyticAt_id 0
  let f1 : Scalar := fun x => f0 x * v x
  have hf1 : ∀ x, AnalyticAt ℝ f1 x := fun x => (hf0 x).mul (analytic_v x)
  have h1 : ∃ x, f1 x ≠ 0 :=
    analytic_mul_exists hf0 analytic_v ⟨![1, 0, 0], by norm_num [f0]⟩
      ⟨![1, 0, 0], by norm_num [v, w]⟩
  let f2 : Scalar := fun x => f1 x * jac μ ν x
  have hf2 : ∀ x, AnalyticAt ℝ f2 x := fun x => (hf1 x).mul (jac_analytic μ ν x)
  have h2 : ∃ x, f2 x ≠ 0 := analytic_mul_exists hf1 (jac_analytic μ ν) h1 (jac_exists_ne hμ hν hd.1)
  let f3 : Scalar := fun x => f2 x * jac ν σ x
  have hf3 : ∀ x, AnalyticAt ℝ f3 x := fun x => (hf2 x).mul (jac_analytic ν σ x)
  have h3 : ∃ x, f3 x ≠ 0 := analytic_mul_exists hf2 (jac_analytic ν σ) h2 (jac_exists_ne hν hσ hd.2.2)
  let f4 : Scalar := fun x => f3 x * jac σ μ x
  have hf4 : ∀ x, AnalyticAt ℝ f4 x := fun x => (hf3 x).mul (jac_analytic σ μ x)
  have h4 : ∃ x, f4 x ≠ 0 :=
    analytic_mul_exists hf3 (jac_analytic σ μ) h3 (jac_exists_ne hσ hμ hd.2.1.symm)
  obtain ⟨p, hp, hne⟩ := present hf4 h4 ho hu
  change (((p 0 * v p) * jac μ ν p) * jac ν σ p) * jac σ μ p ≠ 0 at hne
  obtain ⟨⟨⟨⟨hp0, hvp0⟩, hj1⟩, hj2⟩, hj3⟩ := by
    simpa only [mul_ne_zero_iff] using hne
  have hvpos : 0 < v p := lt_of_le_of_ne (by unfold v; positivity) hvp0.symm
  exact ⟨p, hp, hp0, hvpos,
    (regular_modes hp0).mpr hj1,
    (regular_modes hp0).mpr hj2,
    (regular_modes hp0).mpr hj3⟩

private def cong (M₀ M₁ N₀ N₁ : ℝ) (g : Point) : Point :=
  ![M₀ ^ 2 * g 0 + 2 * M₀ * M₁ * g 1 + M₁ ^ 2 * g 2,
    M₀ * N₀ * g 0 + (M₀ * N₁ + M₁ * N₀) * g 1 + M₁ * N₁ * g 2,
    N₀ ^ 2 * g 0 + 2 * N₀ * N₁ * g 1 + N₁ ^ 2 * g 2]

private lemma gram_cong_mode (μ ν : ℝ) {p y : Point} (hy : 0 < v y)
    (hu : u y = u p) (hv : v y = v p) :
    Flows.gram (mode μ) (mode ν) y =
      cong (√μ * Real.sinh (√μ * u p)) (2 * rho p * deriv (DistanceCone.profile μ) (v p))
           (√ν * Real.sinh (√ν * u p)) (2 * rho p * deriv (DistanceCone.profile ν) (v p))
           (Flows.gram u rho y) := by
  have hrp : rho y = rho p := by unfold rho; rw [hv]
  have hpos : 0 < rho p := by rw [← hrp]; exact sqrt_pos.mpr hy
  have ha : gradient (mode μ) y =
      (√μ * Real.sinh (√μ * u p)) • gradient u y +
      (2 * rho p * deriv (DistanceCone.profile μ) (v p)) • gradient rho y := by
    rw [grad_mode μ y, hu, hv, grad_rho hy, smul_smul, hrp]
    congr 2
    field_simp [hpos.ne']
  have hb : gradient (mode ν) y =
      (√ν * Real.sinh (√ν * u p)) • gradient u y +
      (2 * rho p * deriv (DistanceCone.profile ν) (v p)) • gradient rho y := by
    rw [grad_mode ν y, hu, hv, grad_rho hy, smul_smul, hrp]
    congr 2
    field_simp [hpos.ne']
  funext i
  fin_cases i
  · change gradient (mode μ) y ⬝ᵥ gradient (mode μ) y =
      (√μ * Real.sinh (√μ * u p)) ^ 2 * (gradient u y ⬝ᵥ gradient u y) +
      2 * (√μ * Real.sinh (√μ * u p)) * (2 * rho p * deriv (DistanceCone.profile μ) (v p)) *
        (gradient u y ⬝ᵥ gradient rho y) +
      (2 * rho p * deriv (DistanceCone.profile μ) (v p)) ^ 2 *
        (gradient rho y ⬝ᵥ gradient rho y)
    rw [ha]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (gradient rho y) (gradient u y)]
    ring
  · change gradient (mode μ) y ⬝ᵥ gradient (mode ν) y =
      (√μ * Real.sinh (√μ * u p)) * (√ν * Real.sinh (√ν * u p)) *
        (gradient u y ⬝ᵥ gradient u y) +
      ((√μ * Real.sinh (√μ * u p)) * (2 * rho p * deriv (DistanceCone.profile ν) (v p)) +
        (2 * rho p * deriv (DistanceCone.profile μ) (v p)) * (√ν * Real.sinh (√ν * u p))) *
        (gradient u y ⬝ᵥ gradient rho y) +
      (2 * rho p * deriv (DistanceCone.profile μ) (v p)) *
        (2 * rho p * deriv (DistanceCone.profile ν) (v p)) *
        (gradient rho y ⬝ᵥ gradient rho y)
    rw [ha, hb]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (gradient rho y) (gradient u y)]
    ring
  · change gradient (mode ν) y ⬝ᵥ gradient (mode ν) y =
      (√ν * Real.sinh (√ν * u p)) ^ 2 * (gradient u y ⬝ᵥ gradient u y) +
      2 * (√ν * Real.sinh (√ν * u p)) * (2 * rho p * deriv (DistanceCone.profile ν) (v p)) *
        (gradient u y ⬝ᵥ gradient rho y) +
      (2 * rho p * deriv (DistanceCone.profile ν) (v p)) ^ 2 *
        (gradient rho y ⬝ᵥ gradient rho y)
    rw [hb]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (gradient rho y) (gradient u y)]
    ring

private lemma cong_dir_ne {M₀ M₁ N₀ N₁ : ℝ} (hdet : M₀ * N₁ - M₁ * N₀ ≠ 0) :
    cong M₀ M₁ N₀ N₁ ![0, 1, 0] ≠ 0 := by
  intro h
  have h0 : 2 * M₀ * M₁ = 0 := by simpa [cong] using congrFun h 0
  have h1 : M₀ * N₁ + M₁ * N₀ = 0 := by simpa [cong] using congrFun h 1
  have h2 : 2 * N₀ * N₁ = 0 := by simpa [cong] using congrFun h 2
  have e0 : M₀ * M₁ = 0 := by linarith
  have e2 : N₀ * N₁ = 0 := by linarith
  rcases mul_eq_zero.mp e0 with hM0 | hM1
  · have : M₁ * N₀ = 0 := by rw [hM0, zero_mul] at h1; linarith
    exact hdet (by rw [hM0, zero_mul, this, sub_zero])
  · have : M₀ * N₁ = 0 := by rw [hM1, zero_mul] at h1; linarith
    exact hdet (by rw [this, hM1, zero_mul, sub_zero])

lemma arc_rank_two {μ ν : ℝ} {B : Set Point} (ho : IsOpen B) {p : Point} (hp : p ∈ B)
    (hreg : ∀ y ∈ B, y 0 ≠ 0 ∧ 0 < v y ∧ jac μ ν y ≠ 0) :
    arcRank (mode μ) (mode ν) B p = 2 := by
  have hp0 := (hreg p hp).1
  have hvp := (hreg p hp).2.1
  have hjp := (hreg p hp).2.2
  have hρp : 0 < rho p := sqrt_pos.mpr hvp
  let M₀ := √μ * Real.sinh (√μ * u p)
  let M₁ := 2 * rho p * deriv (DistanceCone.profile μ) (v p)
  let N₀ := √ν * Real.sinh (√ν * u p)
  let N₁ := 2 * rho p * deriv (DistanceCone.profile ν) (v p)
  have hdet : M₀ * N₁ - M₁ * N₀ ≠ 0 := by
    have : M₀ * N₁ - M₁ * N₀ = 2 * rho p * jac μ ν p := by
      unfold M₀ M₁ N₀ N₁ jac; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hρp.ne') hjp
  have hconst_uv : ∀ y ∈ arc (mode μ) (mode ν) B p, u y = u p ∧ v y = v p := by
    have hR : RegularArc (mode μ) (mode ν) B p :=
      ⟨ho, hp, fun x _ => analytic_mode μ x, fun x _ => analytic_mode ν x,
        fun x hx => (regular_modes (hreg x (on_arc hx).1).1).mpr (hreg x (on_arc hx).1).2.2⟩
    have hz_u : ∀ y ∈ arc (mode μ) (mode ν) B p, Z (mode μ) (mode ν) u y = 0 := by
      intro y _
      change D (tangent (mode μ) (mode ν) y) u y = 0
      rw [D_grad _ (analytic_u y), tangent, grad_mode μ y, grad_mode ν y]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        cross_self, smul_zero, zero_add, add_zero, dotProduct_add, dotProduct_smul,
        dotProduct_neg, ← cross_anticomm (gradient v y) (gradient u y),
        dot_cross_self, smul_eq_mul, mul_zero]
      ring
    have hz_v : ∀ y ∈ arc (mode μ) (mode ν) B p, Z (mode μ) (mode ν) v y = 0 := by
      intro y _
      change D (tangent (mode μ) (mode ν) y) v y = 0
      rw [D_grad _ (analytic_v y), tangent, grad_mode μ y, grad_mode ν y]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        cross_self, smul_zero, zero_add, add_zero, dotProduct_add, dotProduct_smul,
        dotProduct_neg, ← cross_anticomm (gradient v y) (gradient u y),
        dot_self_cross, smul_eq_mul, mul_zero]
      ring
    exact fun y hy =>
      ⟨hR.constant (fun x _ => analytic_u x) hz_u y hy,
       hR.constant (fun x _ => analytic_v x) hz_v y hy⟩
  have hle : arcRank (mode μ) (mode ν) B p ≤ 2 := by
    refine rankOn_le_two (mem_connectedComponentIn (self_mem_fibre hp _ _))
      (cong_dir_ne hdet) ?_
    intro y hy
    obtain ⟨huy, hvy⟩ := hconst_uv y hy
    have hvy_pos : 0 < v y := hvy.symm ▸ hvp
    refine ⟨tParam y - tParam p, ?_⟩
    rw [gram_cong_mode μ ν hvy_pos huy hvy, gram_cong_mode μ ν hvp rfl rfl,
      gram_urho hvy_pos, gram_urho hvp]
    have heq_t :
        cong M₀ M₁ N₀ N₁ (![1, 0, 1] + tParam y • ![0, 1, 0]) -
        cong M₀ M₁ N₀ N₁ (![1, 0, 1] + tParam p • ![0, 1, 0]) =
        (tParam y - tParam p) • cong M₀ M₁ N₀ N₁ ![0, 1, 0] := by
      funext i
      fin_cases i <;> simp [cong] <;> ring
    exact heq_t
  have hge : 2 ≤ arcRank (mode μ) (mode ν) B p := by
    let θ₀ : ℝ := Complex.arg ((p 0 : ℂ) + (w p : ℂ) * Complex.I)
    have hnorm : ‖(p 0 : ℂ) + (w p : ℂ) * Complex.I‖ = rho p := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [rho, v, pow_two]
    have hcos : rho p * Real.cos θ₀ = p 0 := by
      have := Complex.norm_mul_cos_arg ((p 0 : ℂ) + (w p : ℂ) * Complex.I)
      simpa [hnorm, θ₀] using this
    have hsin : rho p * Real.sin θ₀ = w p := by
      have := Complex.norm_mul_sin_arg ((p 0 : ℂ) + (w p : ℂ) * Complex.I)
      simpa [hnorm, θ₀] using this
    let γ : ℝ → Point := fun θ =>
      ![rho p * Real.cos θ, (5 / 4 : ℝ) * (rho p * Real.sin θ - (3 / 5 : ℝ) * p 2), p 2]
    have hself : γ θ₀ = p := by
      funext i
      fin_cases i
      · simp [γ, hcos]
      · simp [γ, hsin, w]; ring
      · simp [γ]
    have hcont : Continuous γ := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> dsimp [γ] <;> fun_prop
    have huv_γ (θ : ℝ) : u (γ θ) = u p ∧ v (γ θ) = v p := by
      refine ⟨by simp [γ, u], ?_⟩
      simp only [γ, v, w, Matrix.cons_val]
      have : (4 / 5 : ℝ) * ((5 / 4 : ℝ) * (rho p * Real.sin θ - (3 / 5 : ℝ) * p 2)) +
          (3 / 5 : ℝ) * p 2 = rho p * Real.sin θ := by ring
      rw [this]
      calc (rho p * Real.cos θ) ^ 2 + (rho p * Real.sin θ) ^ 2
          = rho p ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = rho p ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = v p := sq_sqrt hvp.le
    have hfib_γ (θ : ℝ) : mode μ (γ θ) = mode μ p ∧ mode ν (γ θ) = mode ν p := by
      simp only [mode, (huv_γ θ).1, (huv_γ θ).2, and_self]
    have harc := curve_in_arc ho hp hself (Eventually.of_forall fun _ => hcont.continuousAt)
      (Eventually.of_forall hfib_γ)
    have hsin_deriv : HasDerivAt (fun θ => Real.sin θ) (Real.cos θ₀) θ₀ :=
      Real.hasDerivAt_sin θ₀
    have hcos_ne : Real.cos θ₀ ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hcos
      exact hp0 hcos.symm
    obtain ⟨θ, hθarc, hθne⟩ : ∃ θ, γ θ ∈ arc (mode μ) (mode ν) B p ∧
        Real.sin θ ≠ Real.sin θ₀ := by
      by_contra! hall
      have hev : (fun θ => Real.sin θ) =ᶠ[𝓝 θ₀] fun _ => Real.sin θ₀ :=
        harc.mono fun θ hθ => hall θ hθ
      exact hcos_ne (hsin_deriv.unique ((hasDerivAt_const θ₀ _).congr_of_eventuallyEq hev))
    have htne : tParam (γ θ) ≠ tParam p := by
      have hwθ : w (γ θ) = rho p * Real.sin θ := by simp [γ, w]; ring
      have hρθ : rho (γ θ) = rho p := by unfold rho; rw [(huv_γ θ).2]
      simp only [tParam, hwθ, hρθ, ← hsin]
      intro heq
      field_simp [hρp.ne'] at heq
      exact hθne heq
    have hgne : Flows.gram (mode μ) (mode ν) (γ θ) ≠ Flows.gram (mode μ) (mode ν) p := by
      intro heq
      have hvy : 0 < v (γ θ) := (huv_γ θ).2.symm ▸ hvp
      rw [gram_cong_mode μ ν hvy (huv_γ θ).1 (huv_γ θ).2,
        gram_cong_mode μ ν hvp rfl rfl, gram_urho hvy, gram_urho hvp] at heq
      have hsub : (tParam (γ θ) - tParam p) • cong M₀ M₁ N₀ N₁ ![0, 1, 0] = 0 := by
        funext i
        have hi := congrFun heq i
        fin_cases i
        · change M₀ ^ 2 * (1 + tParam (γ θ) * 0) + 2 * M₀ * M₁ * (0 + tParam (γ θ) * 1) +
            M₁ ^ 2 * (1 + tParam (γ θ) * 0) =
            M₀ ^ 2 * (1 + tParam p * 0) + 2 * M₀ * M₁ * (0 + tParam p * 1) +
            M₁ ^ 2 * (1 + tParam p * 0) at hi
          change (tParam (γ θ) - tParam p) * (M₀ ^ 2 * 0 + 2 * M₀ * M₁ * 1 + M₁ ^ 2 * 0) = 0
          linarith
        · change M₀ * N₀ * (1 + tParam (γ θ) * 0) +
            (M₀ * N₁ + M₁ * N₀) * (0 + tParam (γ θ) * 1) +
            M₁ * N₁ * (1 + tParam (γ θ) * 0) =
            M₀ * N₀ * (1 + tParam p * 0) +
            (M₀ * N₁ + M₁ * N₀) * (0 + tParam p * 1) +
            M₁ * N₁ * (1 + tParam p * 0) at hi
          change (tParam (γ θ) - tParam p) *
            (M₀ * N₀ * 0 + (M₀ * N₁ + M₁ * N₀) * 1 + M₁ * N₁ * 0) = 0
          linarith
        · change N₀ ^ 2 * (1 + tParam (γ θ) * 0) + 2 * N₀ * N₁ * (0 + tParam (γ θ) * 1) +
            N₁ ^ 2 * (1 + tParam (γ θ) * 0) =
            N₀ ^ 2 * (1 + tParam p * 0) + 2 * N₀ * N₁ * (0 + tParam p * 1) +
            N₁ ^ 2 * (1 + tParam p * 0) at hi
          change (tParam (γ θ) - tParam p) * (N₀ ^ 2 * 0 + 2 * N₀ * N₁ * 1 + N₁ ^ 2 * 0) = 0
          linarith
      exact (smul_eq_zero.mp hsub).elim (sub_ne_zero.mpr htne) (cong_dir_ne hdet)
    exact two_le_rankOn (mem_connectedComponentIn (self_mem_fibre hp _ _)) hθarc hgne
  omega

theorem balls {μ ν σ : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hσ : 0 < σ)
    (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ) {B : Set Point} (ho : IsOpen B) (hu : B.Nonempty) :
    let a := mode μ
    let b := mode ν
    let d := mode σ
    ∃ p R, 0 < R ∧ ball p R ⊆ B ∧
      (∀ y ∈ ball p R, y 0 ≠ 0 ∧ 0 < v y ∧ jac μ ν y ≠ 0) ∧
      Triple (ball p R) a b d μ ν σ ∧
      pairRank (ball p R) a b = 2 ∧
      Belongs (ball p R) a b d .two ∧
      Bivariate.discriminant (![0, 1, 0] : Point) < 0 := by
  intro a b d
  obtain ⟨p, hp, hx, hv, h1, h2, h3⟩ := exists_all_regular hμ hν hσ hd ho hu
  let S : Set Point :=
    ((B ∩ {y | y 0 ≠ 0}) ∩ {y | 0 < v y}) ∩
    (({y | jac μ ν y ≠ 0} ∩ {y | jac ν σ y ≠ 0}) ∩ {y | jac σ μ y ≠ 0})
  have hS : IsOpen S := by
    refine (((ho.inter (isOpen_ne.preimage (continuous_apply 0))).inter
      (isOpen_lt continuous_const (by unfold v w; fun_prop))).inter ?_)
    have hjopen (α β : ℝ) : IsOpen {y : Point | jac α β y ≠ 0} :=
      isOpen_iff_mem_nhds.mpr fun y hy => (jac_analytic α β y).continuousAt.eventually_ne hy
    exact ((hjopen μ ν).inter (hjopen ν σ)).inter (hjopen σ μ)
  have hpS : p ∈ S :=
    ⟨⟨⟨hp, hx⟩, hv⟩,
      ⟨⟨(regular_modes hx).mp h1, (regular_modes hx).mp h2⟩, (regular_modes hx).mp h3⟩⟩
  obtain ⟨R, hR, hsub⟩ := Taylor.room hS hpS
  have hball : ball p R ⊆ B := fun y hy => (hsub p (mem_ball hR) hy).1.1.1
  have hreg : ∀ y ∈ ball p R, y 0 ≠ 0 ∧ 0 < v y ∧ jac μ ν y ≠ 0 := fun y hy =>
    let hm := hsub p (mem_ball hR) hy
    ⟨hm.1.1.2, hm.1.2, hm.2.1.1⟩
  have hreg2 : ∀ y ∈ ball p R, regular b d y := fun y hy =>
    let hm := hsub p (mem_ball hR) hy
    (regular_modes hm.1.1.2).mpr hm.2.1.2
  have hreg3 : ∀ y ∈ ball p R, regular d a y := fun y hy =>
    let hm := hsub p (mem_ball hR) hy
    (regular_modes hm.1.1.2).mpr hm.2.2
  have ht : Triple (ball p R) a b d μ ν σ :=
    ⟨hd, eigen_mode hμ.le _, eigen_mode hν.le _, eigen_mode hσ.le _,
      fun y hy => plane_modes_of_regular (hreg y hy).1 (hreg y hy).2.2⟩
  have hact : Active (ball p R) a b :=
    ⟨p, mem_ball hR, (regular_modes hx).mpr ((regular_modes hx).mp h1)⟩
  have hgen : genericRank (ball p R) a b d = 2 :=
    fixed_rank ht (open_ball p R) (preconnected_ball p R) hact
      fun y hy => arc_rank_two (open_ball p R) hy hreg
  have hpr : pairRank (ball p R) a b = 2 :=
    (active_rank ht (open_ball p R) (preconnected_ball p R) hact).trans hgen
  have hbel : Belongs (ball p R) a b d .two := by
    have ⟨hv', hi'⟩ := independent_at (open_ball p R) (mem_ball hR) h1
      (hreg2 p (mem_ball hR)) (hreg3 p (mem_ball hR))
    exact ⟨hv', hi', hgen⟩
  exact ⟨p, R, hR, hball, hreg, ht, hpr, hbel, hyperbolic_dir⟩

end Tilted

end Heat.Helmholtz.Witness
