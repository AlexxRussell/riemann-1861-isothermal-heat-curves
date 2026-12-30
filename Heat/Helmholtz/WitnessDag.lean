module

public import Heat.Helmholtz.WitnessConeODE
public import Heat.Weighted.Cylinder
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! Explicit witnesses for Branches 84, 83, and 85 of Remark `rem:m2-dag-examples`
(from `code/checks/check_40_q9_p9b_m3_r2_dag.py:89-101`):
using the cylindrical angle `φ = arccos(x / r)` on the upper half-space `y > 0`
and harmonic factor `h = φ z` (orthogonal to `r`),
  - Branch 84 (`c₀ = 1`) / Branch 83 (`c₀ = 0`): `(I_0(ρ) φ z, I_0(2ρ) φ z, c₀)`,
    `λ = (1, 4, 0)`, `pairRank = 2`, constant third mode;
  - Branch 85: `(I_0(ρ), I_0(2ρ), I_0(3ρ) φ z)`, `λ = (1, 4, 9)`,
    dependent pair `(a, b)` with `Belongs ... .dependent`, and `pairRank = 2` on both
    mixed pairs `(a, c)` and `(b, c)`. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Dag

open Heat.Weighted (upper upper_open r r_pos r_sq smooth_r grad_r norm_r lap_r)

def s (p : Point) : ℝ := p 0 ^ 2 + p 1 ^ 2
def phi (p : Point) : ℝ := Real.arccos (p 0 / r p)
def h (p : Point) : ℝ := phi p * p 2
def normH (p : Point) : ℝ := p 2 ^ 2 / s p + phi p ^ 2
def nVec (p : Point) : Point := ![2 * p 1 * phi p, -2 * p 0 * phi p, 2 * p 2]

lemma s_pos {p : Point} (hp : p ∈ upper) : 0 < s p := by
  have : 0 < p 1 := hp; unfold s; positivity

lemma s_eq_rsq (p : Point) : s p = r p ^ 2 := (r_sq p).symm

lemma smooth_s (p : Point) : ContDiffAt ℝ 2 s p := by unfold s; fun_prop

lemma analytic_s (p : Point) : AnalyticAt ℝ s p :=
  ((anaCoord analyticAt_id 0).pow 2).add ((anaCoord analyticAt_id 1).pow 2)

lemma phi_eq_arctan {p : Point} (hp : p ∈ upper) :
    phi p = Real.pi / 2 - Real.arctan (p 0 / p 1) := by
  have hy : 0 < p 1 := hp
  have hr : 0 < r p := r_pos hp
  have h1 : -(Real.pi / 2) < Real.arctan (p 0 / p 1) := Real.neg_pi_div_two_lt_arctan _
  have h2 : Real.arctan (p 0 / p 1) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hval : Real.cos (Real.pi / 2 - Real.arctan (p 0 / p 1)) = p 0 / r p := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
    have hsq : √(1 + (p 0 / p 1) ^ 2) = r p / p 1 := by
      have hv : 1 + (p 0 / p 1) ^ 2 = (r p / p 1) ^ 2 := by
        field_simp [hy.ne']; linarith [r_sq p]
      rw [hv, Real.sqrt_sq (div_pos hr hy).le]
    rw [hsq]; field_simp [hy.ne', hr.ne']
  rw [phi, ← hval, Real.arccos_cos (by linarith) (by linarith)]

private lemma analyticAt_arctan (t : ℝ) : AnalyticAt ℝ Real.arctan t := by
  let L : ℝ → ℝ := fun u => (Complex.log (1 + Complex.I * (u : ℂ))).im
  have hEq : Real.arctan = L := by
    have hd : ∀ u : ℝ, HasDerivAt (fun v => Real.arctan v - L v) 0 u := by
      intro u
      have hslit : (1 : ℂ) + Complex.I * (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
      have harg : HasDerivAt (fun v : ℝ => (1 : ℂ) + Complex.I * (v : ℂ)) Complex.I u := by
        simpa using ((hasDerivAt_id' u).ofReal_comp.const_mul Complex.I).const_add 1
      have hlog : HasDerivAt (fun v : ℝ => Complex.log (1 + Complex.I * (v : ℂ)))
          (Complex.I / (1 + Complex.I * (u : ℂ))) u := by
        have hf : HasFDerivAt Complex.log (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            ((1 + Complex.I * (u : ℂ))⁻¹)) (1 + Complex.I * (u : ℂ)) :=
          (Complex.hasDerivAt_log hslit).hasFDerivAt
        have hcomp := (hf.restrictScalars ℝ).comp_hasDerivAt u harg
        refine hcomp.congr_deriv ?_
        simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
          smul_eq_mul]
        rw [show (1 : ℂ →L[ℂ] ℂ) Complex.I = Complex.I from rfl]
        ring
      have him : HasDerivAt L (1 / (1 + u ^ 2)) u := by
        have hc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hlog
        refine hc.congr_deriv ?_
        have hden : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
        have hne : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
          intro he; have := congrArg Complex.re he; simp at this
        have hval : Complex.I / (1 + Complex.I * (u : ℂ)) =
            ((u / (1 + u ^ 2) : ℝ) : ℂ) + ((1 / (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
          rw [div_eq_iff hne]
          push_cast
          have hd' : (1 : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
          field_simp [hd']
          ring_nf; rw [Complex.I_sq]; ring
        change (Complex.I / (1 + Complex.I * (u : ℂ))).im = _
        rw [hval, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      exact ((Real.hasDerivAt_arctan u).sub him).congr_deriv (sub_self _)
    funext u
    have heq := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt)
      (fun v => (hd v).deriv) u 0
    have h0 : Real.arctan 0 - L 0 = 0 := by simp [L]
    linarith
  rw [hEq]
  have hslit : (1 : ℂ) + Complex.I * (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  have hlog_ana : AnalyticAt ℂ Complex.log (1 + Complex.I * (t : ℂ)) :=
    (Complex.analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr
      (fun z hz => (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt) _ hslit
  have harg : AnalyticAt ℝ (fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) t :=
    analyticAt_const.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt t))
  have hlog : AnalyticAt ℝ (fun u : ℝ => Complex.log (1 + Complex.I * (u : ℂ))) t :=
    AnalyticAt.comp (g := Complex.log) (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ))
      hlog_ana.restrictScalars harg
  exact (Complex.imCLM.analyticAt _).comp hlog

lemma analytic_phi {p : Point} (hp : p ∈ upper) : AnalyticAt ℝ phi p := by
  have hdiv : AnalyticAt ℝ (fun q : Point => Real.pi / 2 - Real.arctan (q 0 / q 1)) p :=
    analyticAt_const.sub ((analyticAt_arctan _).comp
      ((anaCoord analyticAt_id 0).div (anaCoord analyticAt_id 1) (show p 1 ≠ 0 from hp.ne')))
  exact hdiv.congr ((upper_open.eventually_mem hp).mono fun _ hq => (phi_eq_arctan hq).symm)

lemma smooth_phi {p : Point} (hp : p ∈ upper) : ContDiffAt ℝ 2 phi p :=
  (analytic_phi hp).contDiffAt (n := 2)

lemma analytic_h {p : Point} (hp : p ∈ upper) : AnalyticAt ℝ h p :=
  (analytic_phi hp).mul (anaCoord analyticAt_id 2)

lemma smooth_h {p : Point} (hp : p ∈ upper) : ContDiffAt ℝ 2 h p :=
  (analytic_h hp).contDiffAt (n := 2)

lemma analytic_normH {p : Point} (hp : p ∈ upper) : AnalyticAt ℝ normH p :=
  (((anaCoord analyticAt_id 2).pow 2).div (analytic_s p) (s_pos hp).ne').add
    ((analytic_phi hp).pow 2)

lemma grad_s (p : Point) : gradient s p = ![2 * p 0, 2 * p 1, 0] := by
  have hp : Partials s (fun q => 2 * q 0) (fun q => 2 * q 1) (fun _ => 0) := by
    constructor <;> funext q <;> apply coordinate_of_deriv <;>
      simp [s, Function.update] <;> compute_derivative
  exact hp.grad p

lemma grad_phi {p : Point} (hp : p ∈ upper) :
    gradient phi p = ![-p 1 / s p, p 0 / s p, 0] := by
  have hy : 0 < p 1 := hp
  have hs_pos : 0 < s p := s_pos hp
  have hev : phi =ᶠ[𝓝 p] fun q => Real.pi / 2 - Real.arctan (q 0 / q 1) :=
    (upper_open.eventually_mem hp).mono fun _ hq => phi_eq_arctan hq
  have hlin (i : Fin 3) : Tendsto (Function.update p i) (𝓝 (p i)) (𝓝 p) := by
    have : Continuous (Function.update p i) :=
      continuous_pi fun j => by by_cases hj : j = i <;> simp [hj, Function.update] <;> fun_prop
    have ht := (this.continuousAt (x := p i)).tendsto
    rwa [Function.update_eq_self] at ht
  funext i
  change coordinate i phi p = _
  apply coordinate_of_deriv
  fin_cases i
  · have hq : HasDerivAt (fun t => t / p 1) (1 / p 1) (p 0) := (hasDerivAt_id' (p 0)).div_const _
    have hd := (hasDerivAt_const (p 0) (Real.pi / 2)).sub
      ((Real.hasDerivAt_arctan (p 0 / p 1)).comp (p 0) hq)
    refine (hd.congr_of_eventuallyEq ((hlin 0).eventually hev |>.mono fun t ht => by
      simpa [Function.update] using ht)).congr_deriv ?_
    change 0 - 1 / (1 + (p 0 / p 1) ^ 2) * (1 / p 1) = -p 1 / s p
    unfold s; field_simp [hy.ne', hs_pos.ne']; ring
  · have hq : HasDerivAt (fun t => p 0 / t) (-p 0 / p 1 ^ 2) (p 1) :=
      ((hasDerivAt_const (p 1) (p 0)).div (hasDerivAt_id' (p 1)) hy.ne').congr_deriv (by ring)
    have hd := (hasDerivAt_const (p 1) (Real.pi / 2)).sub
      ((Real.hasDerivAt_arctan (p 0 / p 1)).comp (p 1) hq)
    refine (hd.congr_of_eventuallyEq ((hlin 1).eventually hev |>.mono fun t ht => by
      simpa [Function.update] using ht)).congr_deriv ?_
    change 0 - 1 / (1 + (p 0 / p 1) ^ 2) * (-p 0 / p 1 ^ 2) = p 0 / s p
    unfold s; field_simp [hy.ne', hs_pos.ne']; ring
  · have hd := hasDerivAt_const (p 2) (Real.pi / 2 - Real.arctan (p 0 / p 1))
    refine (hd.congr_of_eventuallyEq ((hlin 2).eventually hev |>.mono fun t ht => by
      simpa [Function.update] using ht)).congr_deriv (by simp)

lemma lap_phi {p : Point} (hp : p ∈ upper) : laplacian phi p = 0 := by
  have hs_pos : 0 < s p := s_pos hp
  have hev : ∀ i : Fin 3, (fun q => coordinate i phi q) =ᶠ[𝓝 p]
      (fun q => (![-q 1 / s q, q 0 / s q, 0] : Point) i) := fun i =>
    (upper_open.eventually_mem hp).mono fun q hq => congrFun (grad_phi hq) i
  have hdd (i : Fin 3) (v : ℝ)
      (hd : HasDerivAt (fun t => (![-Function.update p i t 1 / s (Function.update p i t),
        Function.update p i t 0 / s (Function.update p i t), 0] : Point) i) v (p i)) :
      coordinate i (coordinate i phi) p = v := by
    apply coordinate_of_deriv
    have hlin : Tendsto (Function.update p i) (𝓝 (p i)) (𝓝 p) := by
      have : Continuous (Function.update p i) :=
        continuous_pi fun j => by by_cases hj : j = i <;> simp [hj, Function.update] <;> fun_prop
      have ht := (this.continuousAt (x := p i)).tendsto
      rwa [Function.update_eq_self] at ht
    exact hd.congr_of_eventuallyEq (hlin.eventually (hev i))
  have h0 := hdd 0 (2 * p 0 * p 1 / s p ^ 2) (by
    have hds : HasDerivAt (fun t => s (Function.update p 0 t)) (2 * p 0) (p 0) := by
      have : (fun t => s (Function.update p 0 t)) = fun t => t ^ 2 + p 1 ^ 2 := by
        funext t; simp [s, Function.update]
      rw [this]; exact ((hasDerivAt_id' (p 0)).pow 2).add_const _ |>.congr_deriv (by ring)
    exact ((hasDerivAt_const (p 0) (-p 1)).div hds hs_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [Function.update])
      |>.congr_deriv (by simp; ring))
  have h1 := hdd 1 (-(2 * p 0 * p 1) / s p ^ 2) (by
    have hds : HasDerivAt (fun t => s (Function.update p 1 t)) (2 * p 1) (p 1) := by
      have : (fun t => s (Function.update p 1 t)) = fun t => p 0 ^ 2 + t ^ 2 := by
        funext t; simp [s, Function.update]
      rw [this]; exact (((hasDerivAt_id' (p 1)).pow 2).const_add _).congr_deriv (by ring)
    exact ((hasDerivAt_const (p 1) (p 0)).div hds hs_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [Function.update])
      |>.congr_deriv (by simp; ring))
  have h2 := hdd 2 0 (by simpa using hasDerivAt_const (p 2) (0 : ℝ))
  change coordinate 0 (coordinate 0 phi) p + coordinate 1 (coordinate 1 phi) p +
    coordinate 2 (coordinate 2 phi) p = 0
  rw [h0, h1, h2]; ring

lemma grad_h {p : Point} (hp : p ∈ upper) :
    gradient h p = ![-p 1 * p 2 / s p, p 0 * p 2 / s p, phi p] := by
  have hz : DifferentiableAt ℝ (fun q : Point => q 2) p := by fun_prop
  change gradient (fun q => phi q * q 2) p = _
  rw [Heat.Weighted.grad_mul ((smooth_phi hp).differentiableAt (by decide)) hz, grad_phi hp]
  have hgz : gradient (fun q : Point => q 2) p = ![0, 0, 1] := by
    funext i; fin_cases i <;> apply coordinate_of_deriv <;> simp [Function.update] <;>
      compute_derivative
  rw [hgz]; funext i; fin_cases i <;> simp <;> ring

lemma lap_h {p : Point} (hp : p ∈ upper) : laplacian h p = 0 := by
  have hz : ContDiffAt ℝ 2 (fun q : Point => q 2) p := by fun_prop
  change laplacian (fun q => phi q * q 2) p = 0
  rw [Heat.Weighted.lap_mul (smooth_phi hp) hz, lap_phi hp, grad_phi hp]
  have hgz : gradient (fun q : Point => q 2) p = ![0, 0, 1] := by
    funext i; fin_cases i <;> apply coordinate_of_deriv <;> simp [Function.update] <;>
      compute_derivative
  have hlz : laplacian (fun q : Point => q 2) p = 0 := Heat.Weighted.lap_Z p
  rw [hgz, hlz, dot₃]; simp

lemma s_h_orth {p : Point} (hp : p ∈ upper) :
    gradient s p ⬝ᵥ gradient h p = 0 := by
  rw [grad_s p, grad_h hp, dot₃]; simp; ring

lemma norm_s (p : Point) : gradient s p ⬝ᵥ gradient s p = 4 * s p := by
  rw [grad_s p, dot₃]; simp [s]; ring

lemma lap_s (p : Point) : laplacian s p = 4 := by
  have hp : Partials s (fun q => 2 * q 0) (fun q => 2 * q 1) (fun _ => 0) := by
    constructor <;> funext q <;> apply coordinate_of_deriv <;>
      simp [s, Function.update] <;> compute_derivative
  rw [hp.trace (x := p) (r := 2) (s := 2) (t := 0)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)]
  norm_num

lemma norm_h {p : Point} (hp : p ∈ upper) :
    gradient h p ⬝ᵥ gradient h p = normH p := by
  have hs_pos : 0 < s p := s_pos hp
  rw [grad_h hp, dot₃]; simp only [normH, Matrix.cons_val]
  field_simp [hs_pos.ne']; unfold s; ring

lemma cross_sh {p : Point} (hp : p ∈ upper) :
    gradient s p ⨯₃ gradient h p = nVec p := by
  have hs_pos : 0 < s p := s_pos hp
  rw [grad_s p, grad_h hp, cross_apply]
  funext i; fin_cases i
  · change (2 * p 1) * phi p - 0 * (p 0 * p 2 / s p) = 2 * p 1 * phi p; ring
  · change 0 * (-p 1 * p 2 / s p) - (2 * p 0) * phi p = -2 * p 0 * phi p; ring
  · change (2 * p 0) * (p 0 * p 2 / s p) - (2 * p 1) * (-p 1 * p 2 / s p) = 2 * p 2
    field_simp [hs_pos.ne']; unfold s; ring

lemma regular_sh {p : Point} (hp : p ∈ upper) (hz : p 2 ≠ 0) : regular s h p := by
  intro he
  rw [cross_sh hp] at he
  have h2 := congrFun he 2
  simp [nVec] at h2
  exact hz h2

lemma D_n_s {p : Point} : D (nVec p) s p = 0 := by
  rw [D_grad (nVec p) (analytic_s p), grad_s p, dot₃]
  simp [nVec]; ring

lemma D_n_phi {p : Point} (hp : p ∈ upper) : D (nVec p) phi p = -2 * phi p := by
  have hs_pos : 0 < s p := s_pos hp
  rw [D_grad (nVec p) (analytic_phi hp), grad_phi hp, dot₃]
  simp only [nVec, Matrix.cons_val]; field_simp [hs_pos.ne']; unfold s; ring

lemma D_n_h {p : Point} (hp : p ∈ upper) : D (nVec p) h p = 0 := by
  have hs_pos : 0 < s p := s_pos hp
  rw [D_grad (nVec p) (analytic_h hp), grad_h hp, dot₃]
  simp only [nVec, Matrix.cons_val]; field_simp [hs_pos.ne']; unfold s; ring

lemma D_n_normH {p : Point} (hp : p ∈ upper) :
    D (nVec p) normH p = 4 * (p 2 ^ 2 / s p - phi p ^ 2) := by
  have hs_pos : 0 < s p := s_pos hp
  have h1 : D (nVec p) (fun q => q 2 ^ 2) p = 4 * p 2 ^ 2 := by
    have ha : Along nVec (fun q => q 2 ^ 2) (fun q => 2 * q 2 * nVec q 2) :=
      (Along.coord nVec 2).sq
    exact (ha.slope p).trans (by simp [nVec]; ring)
  have h1' : D (nVec p) (fun q => q 2 ^ 2 / s q) p = 4 * p 2 ^ 2 / s p := by
    have hnum := D_line (x := p) (nVec p) ((anaCoord (A := id) analyticAt_id 2).pow 2)
    have hden := D_line (x := p) (nVec p) (analytic_s p)
    have hd := hnum.div hden (by simpa using hs_pos.ne')
    have hval := (D_line (x := p) (nVec p) (((anaCoord (A := id) analyticAt_id 2).pow 2).div
      (analytic_s p) hs_pos.ne')).unique hd
    change D (nVec p) (fun q => q 2 ^ 2 / s q) p =
      (D (nVec p) (fun q => q 2 ^ 2) p * s (p + (0 : ℝ) • nVec p) -
        (p + (0 : ℝ) • nVec p) 2 ^ 2 * D (nVec p) s p) / s (p + (0 : ℝ) • nVec p) ^ 2 at hval
    rw [h1, D_n_s] at hval
    exact hval.trans (by simp only [zero_smul, add_zero]; field_simp [hs_pos.ne']; ring)
  have h2' : D (nVec p) (fun q => phi q ^ 2) p = -4 * phi p ^ 2 := by
    have hd := (D_line (nVec p) (analytic_phi hp)).pow 2
    have hval := (D_line (nVec p) ((analytic_phi hp).pow 2)).unique hd
    rw [D_n_phi hp] at hval
    exact hval.trans (by simp only [zero_smul, add_zero]; ring)
  have hadd : D (nVec p) (fun q => q 2 ^ 2 / s q + phi q ^ 2) p =
      D (nVec p) (fun q => q 2 ^ 2 / s q) p + D (nVec p) (fun q => phi q ^ 2) p :=
    D_add (nVec p) (((anaCoord analyticAt_id 2).pow 2).div (analytic_s p) hs_pos.ne')
      ((analytic_phi hp).pow 2)
  change D (nVec p) (fun q => q 2 ^ 2 / s q + phi q ^ 2) p = _
  rw [hadd, h1', h2']; ring

def modeS (μ : ℝ) (p : Point) : ℝ := DistanceCone.profile μ (s p)
def modeH (μ : ℝ) (p : Point) : ℝ := modeS μ p * h p

lemma analytic_modeS (μ : ℝ) (p : Point) : AnalyticAt ℝ (modeS μ) p :=
  AnalyticAt.comp (g := DistanceCone.profile μ) (f := s)
    (DistanceCone.analytic_profile μ (s p)) (analytic_s p)

lemma analytic_modeH (μ : ℝ) {p : Point} (hp : p ∈ upper) : AnalyticAt ℝ (modeH μ) p :=
  (analytic_modeS μ p).mul (analytic_h hp)

lemma grad_modeS (μ : ℝ) (p : Point) :
    gradient (modeS μ) p = deriv (DistanceCone.profile μ) (s p) • gradient s p :=
  Heat.Weighted.grad_scalar ((smooth_s p).differentiableAt (by decide))
    ((DistanceCone.smooth_profile μ (s p)).differentiableAt (by decide))

lemma grad_modeH (μ : ℝ) {p : Point} (hp : p ∈ upper) :
    gradient (modeH μ) p =
      (h p * deriv (DistanceCone.profile μ) (s p)) • gradient s p +
      DistanceCone.profile μ (s p) • gradient h p := by
  change gradient (fun q => (DistanceCone.profile μ ∘ s) q * h q) p = _
  rw [Heat.Weighted.grad_mul
      (((DistanceCone.smooth_profile μ (s p)).comp p (smooth_s p)).differentiableAt (by decide))
      ((smooth_h hp).differentiableAt (by decide)),
    Heat.Weighted.grad_scalar ((smooth_s p).differentiableAt (by decide))
      ((DistanceCone.smooth_profile μ (s p)).differentiableAt (by decide)),
    smul_smul]
  dsimp only [Function.comp_apply]

lemma eigen_modeS (μ : ℝ) (B : Set Point) : EigenOn B (modeS μ) μ := by
  refine ⟨fun p _ => ((DistanceCone.smooth_profile μ (s p)).comp p (smooth_s p)).contDiffWithinAt,
    fun p _ => ?_⟩
  change laplacian (DistanceCone.profile μ ∘ s) p = _
  rw [Heat.Weighted.lap_scalar (smooth_s p) (DistanceCone.smooth_profile μ (s p)),
    norm_s p, lap_s p]
  have hode := DistanceCone.ode_profile μ (s p)
  unfold modeS; linarith

lemma eigen_modeH (μ : ℝ) {B : Set Point} (hB : B ⊆ upper) : EigenOn B (modeH μ) μ := by
  refine ⟨fun p hp => (((DistanceCone.smooth_profile μ (s p)).comp p (smooth_s p)).mul
    (smooth_h (hB hp))).contDiffWithinAt, fun p hp => ?_⟩
  have hS : ContDiffAt ℝ 2 (modeS μ) p :=
    (DistanceCone.smooth_profile μ (s p)).comp p (smooth_s p)
  change laplacian (fun q => modeS μ q * h q) p = _
  rw [Heat.Weighted.lap_mul hS (smooth_h (hB hp)), (eigen_modeS μ B).2 p hp, lap_h (hB hp)]
  have hgS : gradient (modeS μ) p = deriv (DistanceCone.profile μ) (s p) • gradient s p :=
    grad_modeS μ p
  rw [hgS, smul_dotProduct, smul_eq_mul, s_h_orth (hB hp)]
  unfold modeH; ring

lemma tangent_modeH (μ ν : ℝ) {p : Point} (hp : p ∈ upper) :
    tangent (modeH μ) (modeH ν) p =
      (h p * DistanceCone.wronskian (DistanceCone.profile ν) (DistanceCone.profile μ) (s p)) •
        nVec p := by
  change gradient (modeH μ) p ⨯₃ gradient (modeH ν) p = _
  rw [grad_modeH μ hp, grad_modeH ν hp]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    cross_self, smul_zero, zero_add, add_zero]
  have hskew : gradient h p ⨯₃ gradient s p = -(gradient s p ⨯₃ gradient h p) := by
    funext i; fin_cases i <;> simp [cross_apply] <;> ring
  rw [hskew, cross_sh hp, smul_smul, smul_smul,
    smul_neg, ← neg_smul, ← add_smul]
  congr 1
  unfold DistanceCone.wronskian
  ring

lemma tangent_modeSH (μ ν : ℝ) {p : Point} (hp : p ∈ upper) :
    tangent (modeS μ) (modeH ν) p =
      (deriv (DistanceCone.profile μ) (s p) * DistanceCone.profile ν (s p)) • nVec p := by
  change gradient (modeS μ) p ⨯₃ gradient (modeH ν) p = _
  rw [grad_modeS μ p, grad_modeH ν hp]
  simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, smul_zero, zero_add]
  rw [cross_sh hp, smul_smul, mul_comm]

lemma D_n_comp_s {f : ℝ → ℝ} {p : Point} (hf : AnalyticAt ℝ f (s p)) :
    D (nVec p) (fun q => f (s q)) p = 0 := by
  have hd : HasDerivAt (fun t : ℝ => f (s (p + t • nVec p)))
      (deriv f (s p) * D (nVec p) s p) 0 := by
    have h1 : HasDerivAt f (deriv f (s p)) (s (p + (0 : ℝ) • nVec p)) := by
      simpa using hf.differentiableAt.hasDerivAt
    exact h1.comp (0 : ℝ) (D_line (nVec p) (analytic_s p))
  have hval := (D_line (nVec p) (AnalyticAt.comp (g := f) (f := s) hf (analytic_s p))).unique hd
  rw [D_n_s, mul_zero] at hval
  exact hval

lemma D_n_mul_normH {p : Point} (hp : p ∈ upper) {F : ℝ → ℝ} {G : Point → ℝ}
    (hF : ∀ t, AnalyticAt ℝ F t) (hG : AnalyticAt ℝ G p) (hDG : D (nVec p) G p = 0) :
    D (nVec p) (fun q => G q + F (s q) * normH q) p = F (s p) * D (nVec p) normH p := by
  have hFs : AnalyticAt ℝ (fun q => F (s q)) p :=
    AnalyticAt.comp (g := F) (f := s) (hF (s p)) (analytic_s p)
  have hadd : D (nVec p) (fun q => G q + F (s q) * normH q) p =
      D (nVec p) G p + D (nVec p) (fun q => F (s q) * normH q) p :=
    D_add (nVec p) hG (hFs.mul (analytic_normH hp))
  have hmul : D (nVec p) (fun q => F (s q) * normH q) p =
      D (nVec p) (fun q => F (s q)) p * normH p + F (s p) * D (nVec p) normH p :=
    D_mul (nVec p) hFs (analytic_normH hp)
  rw [hadd, hDG, hmul, D_n_comp_s (hF (s p))]
  ring

private lemma D_n_h_sq {p : Point} (hp : p ∈ upper) :
    D (nVec p) (fun q => h q ^ 2) p = 0 := by
  have hd := (D_line (nVec p) (analytic_h hp)).pow 2
  have hval := (D_line (nVec p) ((analytic_h hp).pow 2)).unique hd
  exact hval.trans (by rw [D_n_h hp]; ring)

private lemma D_n_mul_s_hsq {f : ℝ → ℝ} {p : Point} (hp : p ∈ upper) (hf : AnalyticAt ℝ f (s p)) :
    D (nVec p) (fun q => f (s q) * h q ^ 2) p = 0 := by
  have hfs : AnalyticAt ℝ (fun q => f (s q)) p :=
    AnalyticAt.comp (g := f) (f := s) hf (analytic_s p)
  have hmul : D (nVec p) (fun q => f (s q) * h q ^ 2) p =
      D (nVec p) (fun q => f (s q)) p * h p ^ 2 + f (s p) * D (nVec p) (fun q => h q ^ 2) p :=
    D_mul (nVec p) hfs ((analytic_h hp).pow 2)
  rw [hmul, D_n_comp_s hf, D_n_h_sq hp]; ring

private lemma analytic_deriv_profile (μ t : ℝ) :
    AnalyticAt ℝ (deriv (DistanceCone.profile μ)) t := by
  rw [DistanceCone.deriv_profile]
  exact analyticAt_const.mul (DistanceCone.analytic_layer 1 μ t)

private lemma D_smul' (k : ℝ) (v : Point) {f : Scalar} {p : Point} (hf : AnalyticAt ℝ f p) :
    D (k • v) f p = k * D v f p := by
  rw [D_grad (k • v) hf, D_grad v hf, dotProduct_smul, smul_eq_mul]

private lemma z_deriv_open {B : Set Point} (hB : IsOpen B) {a b : Scalar} {H : Point → Point}
    {g : Scalar} {p : Point} {i : Fin 3} (hp : p ∈ B) (hH : AnalyticAt ℝ H p)
    (hg : AnalyticAt ℝ g p) (he : ∀ y ∈ B, H y i = g y) :
    Z a b H p i = D (tangent a b p) g p := by
  change D (tangent a b p) H p i = _
  rw [← D_coord (tangent a b p) hH i]
  have hlin : Tendsto (fun t : ℝ => p + t • tangent a b p) (𝓝 0) (𝓝 p) := by
    have : Continuous (fun t : ℝ => p + t • tangent a b p) := by fun_prop
    simpa using (this.continuousAt (x := (0 : ℝ))).tendsto
  have hev : (fun t : ℝ => H (p + t • tangent a b p) i) =ᶠ[𝓝 0]
      (fun t : ℝ => g (p + t • tangent a b p)) :=
    (hlin.eventually (hB.eventually_mem hp)).mono fun t ht => he _ ht
  exact (D_line (tangent a b p) ((anaCoord hH i))).unique
    ((D_line (tangent a b p) hg).congr_of_eventuallyEq hev)

private lemma D_n_normH_ana {B : Set Point} (hB : IsOpen B) (hBu : B ⊆ upper)
    {p : Point} (hp : p ∈ B) :
    AnalyticAt ℝ (fun q => D (nVec q) normH q) p := by
  have : (fun q => D (nVec q) normH q) =ᶠ[𝓝 p]
      (fun q => 4 * (q 2 ^ 2 / s q - phi q ^ 2)) :=
    (hB.eventually_mem hp).mono fun q hq => D_n_normH (hBu hq)
  exact (analyticAt_const.mul
    ((((anaCoord analyticAt_id 2).pow 2).div (analytic_s p) (s_pos (hBu hp)).ne').sub
      ((analytic_phi (hBu hp)).pow 2))).congr this.symm

private lemma straight_pair_rank_two {B : Set Point} (hB : IsOpen B) (hBu : B ⊆ upper)
    {a b : Scalar} {cW : Scalar} {P0 P1 P2 : ℝ → ℝ}
    (hga : AnalyticOnNhd ℝ a B) (hgb : AnalyticOnNhd ℝ b B)
    (hW_eq : ∀ q ∈ B, tangent a b q = cW q • nVec q)
    (hcW_ana : ∀ q ∈ B, AnalyticAt ℝ cW q)
    (hP0 : ∀ t, AnalyticAt ℝ P0 t) (hP1 : ∀ t, AnalyticAt ℝ P1 t) (hP2 : ∀ t, AnalyticAt ℝ P2 t)
    (hfirst : ∀ q ∈ B,
      first a b q 0 = (cW q * D (nVec q) normH q) * P0 (s q) ∧
      first a b q 1 = (cW q * D (nVec q) normH q) * P1 (s q) ∧
      first a b q 2 = (cW q * D (nVec q) normH q) * P2 (s q)) :
    (∀ p ∈ B, wedge a b p = 0) ∧
    (∀ {p : Point}, p ∈ B → cW p ≠ 0 → D (nVec p) normH p ≠ 0 →
      (P0 (s p) ≠ 0 ∨ P1 (s p) ≠ 0 ∨ P2 (s p) ≠ 0) → first a b p ≠ 0) := by
  have hsec_i {p : Point} (hp : p ∈ B) (i : Fin 3) (P : ℝ → ℝ)
      (hP : ∀ t, AnalyticAt ℝ P t)
      (hf : ∀ q ∈ B, first a b q i = (cW q * D (nVec q) normH q) * P (s q)) :
      second a b p i =
        D (tangent a b p) (fun q => cW q * D (nVec q) normH q) p * P (s p) := by
    have hDnorm := D_n_normH_ana hB hBu hp
    have hPs : AnalyticAt ℝ (fun q => P (s q)) p :=
      AnalyticAt.comp (g := P) (f := s) (hP (s p)) (analytic_s p)
    have hZ := z_deriv_open hB (a := a) (b := b) hp (anaFirst (hga p hp) (hgb p hp))
      (((hcW_ana p hp).mul hDnorm).mul hPs) hf
    have hmul : D (tangent a b p) (fun q => (cW q * D (nVec q) normH q) * P (s q)) p =
        D (tangent a b p) (fun q => cW q * D (nVec q) normH q) p * P (s p) +
        (cW p * D (nVec p) normH p) * D (tangent a b p) (fun q => P (s q)) p :=
      D_mul (tangent a b p) ((hcW_ana p hp).mul hDnorm) hPs
    rw [second, hZ]
    change D (tangent a b p) (fun q => (cW q * D (nVec q) normH q) * P (s q)) p = _
    rw [hmul, hW_eq p hp, D_smul' (cW p) (nVec p) hPs, D_n_comp_s (hP (s p))]
    ring
  refine ⟨fun p hp => ?_, fun {p} hp hcW hDn hP hzero => ?_⟩
  · let u := cW p * D (nVec p) normH p
    let v := D (tangent a b p) (fun q => cW q * D (nVec q) normH q) p
    let w : Point := ![P0 (s p), P1 (s p), P2 (s p)]
    have hf : first a b p = u • w := by
      funext i; fin_cases i
      · exact (hfirst p hp).1
      · exact (hfirst p hp).2.1
      · exact (hfirst p hp).2.2
    have hg : second a b p = v • w := by
      funext i; fin_cases i
      · exact hsec_i hp 0 P0 hP0 fun q hq => (hfirst q hq).1
      · exact hsec_i hp 1 P1 hP1 fun q hq => (hfirst q hq).2.1
      · exact hsec_i hp 2 P2 hP2 fun q hq => (hfirst q hq).2.2
    rw [wedge, hf, hg, map_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, smul_zero]
  · rcases hP with h0 | h1 | h2
    · have := congrFun hzero 0
      rw [(hfirst p hp).1, Pi.zero_apply] at this
      exact mul_ne_zero (mul_ne_zero hcW hDn) h0 this
    · have := congrFun hzero 1
      rw [(hfirst p hp).2.1, Pi.zero_apply] at this
      exact mul_ne_zero (mul_ne_zero hcW hDn) h1 this
    · have := congrFun hzero 2
      rw [(hfirst p hp).2.2, Pi.zero_apply] at this
      exact mul_ne_zero (mul_ne_zero hcW hDn) h2 this

private lemma first_modeH {B : Set Point} (hB : IsOpen B) (hBu : B ⊆ upper)
    (μ ν : ℝ) :
    (∀ p ∈ B, wedge (modeH μ) (modeH ν) p = 0) ∧
    (∀ {p : Point}, p ∈ B → h p ≠ 0 →
      DistanceCone.wronskian (DistanceCone.profile ν) (DistanceCone.profile μ) (s p) ≠ 0 →
      D (nVec p) normH p ≠ 0 → first (modeH μ) (modeH ν) p ≠ 0) := by
  let a := modeH μ
  let b := modeH ν
  let cW : Scalar := fun q =>
    h q * DistanceCone.wronskian (DistanceCone.profile ν) (DistanceCone.profile μ) (s q)
  have hga : AnalyticOnNhd ℝ a B := fun q hq => analytic_modeH μ (hBu hq)
  have hgb : AnalyticOnNhd ℝ b B := fun q hq => analytic_modeH ν (hBu hq)
  have hcW_ana : ∀ q ∈ B, AnalyticAt ℝ cW q := fun q hq =>
    (analytic_h (hBu hq)).mul (AnalyticAt.comp (g := DistanceCone.wronskian _ _) (f := s)
      (DistanceCone.analytic_wronskian ν μ (s q)) (analytic_s q))
  have hW_eq : ∀ q ∈ B, tangent a b q = cW q • nVec q := fun q hq =>
    tangent_modeH μ ν (hBu hq)
  let Gc (α β : ℝ) : ℝ → ℝ := fun t => 4 * t * deriv (DistanceCone.profile α) t *
      deriv (DistanceCone.profile β) t
  let Pc (α β : ℝ) : ℝ → ℝ := fun t => DistanceCone.profile α t * DistanceCone.profile β t
  have hP_ana (α β t : ℝ) : AnalyticAt ℝ (Pc α β) t :=
    (DistanceCone.analytic_profile α t).mul (DistanceCone.analytic_profile β t)
  have hentry (i : Fin 3) (α β : ℝ)
      (hgi : ∀ q ∈ B, Flows.gram a b q i = Gc α β (s q) * h q ^ 2 + Pc α β (s q) * normH q) :
      ∀ q ∈ B, first a b q i = (cW q * D (nVec q) normH q) * Pc α β (s q) := by
    intro q hq
    have hGc : AnalyticAt ℝ (Gc α β) (s q) :=
      ((analyticAt_const.mul analyticAt_id).mul (analytic_deriv_profile α (s q))).mul
        (analytic_deriv_profile β (s q))
    have hG0 : AnalyticAt ℝ (fun x => Gc α β (s x) * h x ^ 2) q :=
      (AnalyticAt.comp (g := Gc α β) (f := s) hGc (analytic_s q)).mul
        ((analytic_h (hBu hq)).pow 2)
    have hrhs : AnalyticAt ℝ (fun x => Gc α β (s x) * h x ^ 2 + Pc α β (s x) * normH x) q :=
      hG0.add ((AnalyticAt.comp (g := Pc α β) (f := s) (hP_ana α β (s q)) (analytic_s q)).mul
        (analytic_normH (hBu hq)))
    have hZ := z_deriv_open hB (a := a) (b := b) hq (anaGram (hga q hq) (hgb q hq)) hrhs hgi
    rw [first, hZ, hW_eq q hq, D_smul' (cW q) (nVec q) hrhs,
      D_n_mul_normH (hBu hq) (hP_ana α β) hG0 (D_n_mul_s_hsq (hBu hq) hGc)]
    ring
  have hgram_eq (α β : ℝ) (q : Point) (hq : q ∈ upper) :
      gradient (modeH α) q ⬝ᵥ gradient (modeH β) q =
        Gc α β (s q) * h q ^ 2 + Pc α β (s q) * normH q := by
    rw [grad_modeH α hq, grad_modeH β hq]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (gradient h q) (gradient s q), s_h_orth hq, norm_s q, norm_h hq]
    simp only [Gc, Pc]; ring
  have hpair := straight_pair_rank_two hB hBu hga hgb hW_eq hcW_ana
    (hP_ana μ μ) (hP_ana μ ν) (hP_ana ν ν) fun q hq =>
      ⟨hentry 0 μ μ (fun x hx => by
          change gradient (modeH μ) x ⬝ᵥ gradient (modeH μ) x = _
          exact hgram_eq μ μ x (hBu hx)) q hq,
       hentry 1 μ ν (fun x hx => by
          change gradient (modeH μ) x ⬝ᵥ gradient (modeH ν) x = _
          exact hgram_eq μ ν x (hBu hx)) q hq,
       hentry 2 ν ν (fun x hx => by
          change gradient (modeH ν) x ⬝ᵥ gradient (modeH ν) x = _
          exact hgram_eq ν ν x (hBu hx)) q hq⟩
  refine ⟨hpair.1, fun {p} hp hh hW hDn => hpair.2 hp (mul_ne_zero hh hW) hDn ?_⟩
  by_contra hall
  push Not at hall
  have h0 : DistanceCone.profile μ (s p) = 0 := by
    have : DistanceCone.profile μ (s p) ^ 2 = 0 := by simpa [Pc, pow_two] using hall.1
    exact eq_zero_of_pow_eq_zero this
  have h1 : DistanceCone.profile ν (s p) = 0 := by
    have : DistanceCone.profile ν (s p) ^ 2 = 0 := by simpa [Pc, pow_two] using hall.2.2
    exact eq_zero_of_pow_eq_zero this
  exact hW (by simp [DistanceCone.wronskian, h0, h1])

private lemma first_modeSH {B : Set Point} (hB : IsOpen B) (hBu : B ⊆ upper)
    (μ ν : ℝ) :
    (∀ p ∈ B, wedge (modeS μ) (modeH ν) p = 0) ∧
    (∀ {p : Point}, p ∈ B → deriv (DistanceCone.profile μ) (s p) ≠ 0 →
      DistanceCone.profile ν (s p) ≠ 0 → D (nVec p) normH p ≠ 0 →
      first (modeS μ) (modeH ν) p ≠ 0) := by
  let a := modeS μ
  let b := modeH ν
  let cW : Scalar := fun q =>
    deriv (DistanceCone.profile μ) (s q) * DistanceCone.profile ν (s q)
  have hga : AnalyticOnNhd ℝ a B := fun q _ => analytic_modeS μ q
  have hgb : AnalyticOnNhd ℝ b B := fun q hq => analytic_modeH ν (hBu hq)
  have hcW_ana : ∀ q ∈ B, AnalyticAt ℝ cW q := fun q _ =>
    (AnalyticAt.comp (g := deriv (DistanceCone.profile μ)) (f := s)
      (analytic_deriv_profile μ (s q)) (analytic_s q)).mul
    (AnalyticAt.comp (g := DistanceCone.profile ν) (f := s)
      (DistanceCone.analytic_profile ν (s q)) (analytic_s q))
  have hW_eq : ∀ q ∈ B, tangent a b q = cW q • nVec q := fun q hq =>
    tangent_modeSH μ ν (hBu hq)
  let P2 : ℝ → ℝ := fun t => DistanceCone.profile ν t ^ 2
  have hP2_ana (t : ℝ) : AnalyticAt ℝ P2 t := (DistanceCone.analytic_profile ν t).pow 2
  have hfirst_all (q : Point) (hq : q ∈ B) :
      first a b q 0 = (cW q * D (nVec q) normH q) * (0 : ℝ) ∧
      first a b q 1 = (cW q * D (nVec q) normH q) * (0 : ℝ) ∧
      first a b q 2 = (cW q * D (nVec q) normH q) * P2 (s q) := by
    have hf0 : first a b q 0 = 0 := by
      let G0 : Scalar := fun x => 4 * s x * deriv (DistanceCone.profile μ) (s x) ^ 2
      have hG0a : AnalyticAt ℝ G0 q :=
        (analyticAt_const.mul (analytic_s q)).mul
          ((AnalyticAt.comp (g := deriv (DistanceCone.profile μ)) (f := s)
            (analytic_deriv_profile μ (s q)) (analytic_s q)).pow 2)
      have hge (x : Point) (_ : x ∈ B) : Flows.gram a b x 0 = G0 x := by
        change gradient (modeS μ) x ⬝ᵥ gradient (modeS μ) x = _
        rw [grad_modeS μ x, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, norm_s x]
        simp only [G0]; ring
      have hZ := z_deriv_open hB (a := a) (b := b) hq (anaGram (hga q hq) (hgb q hq)) hG0a hge
      have hDG0 : D (nVec q) G0 q = 0 := by
        have hcomp : AnalyticAt ℝ (fun x => deriv (DistanceCone.profile μ) (s x) ^ 2) q :=
          (AnalyticAt.comp (g := deriv (DistanceCone.profile μ)) (f := s)
            (analytic_deriv_profile μ (s q)) (analytic_s q)).pow 2
        have hDsq : D (nVec q) (fun x => deriv (DistanceCone.profile μ) (s x) ^ 2) q = 0 := by
          have hd := (D_line (nVec q) (AnalyticAt.comp (g := deriv (DistanceCone.profile μ))
            (f := s) (analytic_deriv_profile μ (s q)) (analytic_s q))).pow 2
          have hval := (D_line (nVec q) hcomp).unique hd
          exact hval.trans (by
            have : D (nVec q) (deriv (DistanceCone.profile μ) ∘ s) q = 0 :=
              D_n_comp_s (analytic_deriv_profile μ (s q))
            rw [this]; ring)
        have hmul : D (nVec q) G0 q =
            D (nVec q) (fun x => 4 * s x) q * deriv (DistanceCone.profile μ) (s q) ^ 2 +
            (4 * s q) * D (nVec q) (fun x => deriv (DistanceCone.profile μ) (s x) ^ 2) q :=
          D_mul (nVec q) (analyticAt_const.mul (analytic_s q)) hcomp
        have h4s : D (nVec q) (fun x => 4 * s x) q = 0 := by
          have := D_mul (nVec q) (analyticAt_const (v := (4 : ℝ))) (analytic_s q)
          exact this.trans (by rw [D_const, D_n_s]; ring)
        rw [hmul, h4s, hDsq]; ring
      rw [first, hZ, hW_eq q hq, D_smul' (cW q) (nVec q) hG0a, hDG0, mul_zero]
    have hf1 : first a b q 1 = 0 := by
      let f1 : ℝ → ℝ := fun t => 4 * t * deriv (DistanceCone.profile μ) t *
        deriv (DistanceCone.profile ν) t
      let G1 : Scalar := fun x => f1 (s x) * h x
      have hf1a (t : ℝ) : AnalyticAt ℝ f1 t :=
        ((analyticAt_const.mul analyticAt_id).mul (analytic_deriv_profile μ t)).mul
          (analytic_deriv_profile ν t)
      have hG1a : AnalyticAt ℝ G1 q :=
        (AnalyticAt.comp (g := f1) (f := s) (hf1a (s q)) (analytic_s q)).mul (analytic_h (hBu hq))
      have hge (x : Point) (hx : x ∈ B) : Flows.gram a b x 1 = G1 x := by
        change gradient (modeS μ) x ⬝ᵥ gradient (modeH ν) x = _
        rw [grad_modeS μ x, grad_modeH ν (hBu hx)]
        simp only [dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [s_h_orth (hBu hx), norm_s x]; simp only [G1, f1]; ring
      have hZ := z_deriv_open hB (a := a) (b := b) hq (anaGram (hga q hq) (hgb q hq)) hG1a hge
      have hDG1 : D (nVec q) G1 q = 0 := by
        have hmul : D (nVec q) G1 q =
            D (nVec q) (fun x => f1 (s x)) q * h q + f1 (s q) * D (nVec q) h q :=
          D_mul (nVec q) (AnalyticAt.comp (g := f1) (f := s) (hf1a (s q)) (analytic_s q))
            (analytic_h (hBu hq))
        rw [hmul, D_n_comp_s (hf1a (s q)), D_n_h (hBu hq)]; ring
      rw [first, hZ, hW_eq q hq, D_smul' (cW q) (nVec q) hG1a, hDG1, mul_zero]
    have hf2 : first a b q 2 = (cW q * D (nVec q) normH q) * P2 (s q) := by
      let G2 : ℝ → ℝ := fun t => 4 * t * deriv (DistanceCone.profile ν) t ^ 2
      have hG2a : AnalyticAt ℝ G2 (s q) :=
        (analyticAt_const.mul analyticAt_id).mul ((analytic_deriv_profile ν (s q)).pow 2)
      have hG0 : AnalyticAt ℝ (fun x => G2 (s x) * h x ^ 2) q :=
        (AnalyticAt.comp (g := G2) (f := s) hG2a (analytic_s q)).mul ((analytic_h (hBu hq)).pow 2)
      have hrhs : AnalyticAt ℝ (fun x => G2 (s x) * h x ^ 2 + P2 (s x) * normH x) q :=
        hG0.add ((AnalyticAt.comp (g := P2) (f := s) (hP2_ana (s q)) (analytic_s q)).mul
          (analytic_normH (hBu hq)))
      have hge (x : Point) (hx : x ∈ B) : Flows.gram a b x 2 =
          G2 (s x) * h x ^ 2 + P2 (s x) * normH x := by
        change gradient (modeH ν) x ⬝ᵥ gradient (modeH ν) x = _
        rw [grad_modeH ν (hBu hx)]
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rw [dotProduct_comm (gradient h x) (gradient s x), s_h_orth (hBu hx),
          norm_s x, norm_h (hBu hx)]
        simp only [G2, P2]; ring
      have hZ := z_deriv_open hB (a := a) (b := b) hq (anaGram (hga q hq) (hgb q hq)) hrhs hge
      rw [first, hZ, hW_eq q hq, D_smul' (cW q) (nVec q) hrhs,
        D_n_mul_normH (hBu hq) hP2_ana hG0 (D_n_mul_s_hsq (hBu hq) hG2a)]
      ring
    exact ⟨by rw [hf0, mul_zero], by rw [hf1, mul_zero], hf2⟩
  have hpair := straight_pair_rank_two hB hBu hga hgb hW_eq hcW_ana
    (fun _ => analyticAt_const) (fun _ => analyticAt_const) hP2_ana hfirst_all
  refine ⟨hpair.1, fun hp hmu hnu hDn =>
    hpair.2 hp (mul_ne_zero hmu hnu) hDn (Or.inr (Or.inr (pow_ne_zero 2 hnu)))⟩

private lemma exists_center :
    ∃ (p : Point) (R : ℝ), 0 < R ∧
      let B := ball p R
      B ⊆ upper ∧
      (∀ q ∈ B, q 2 ≠ 0 ∧ h q ≠ 0 ∧ D (nVec q) normH q ≠ 0 ∧
        DistanceCone.wronskian (DistanceCone.profile 4) (DistanceCone.profile 1) (s q) ≠ 0 ∧
        deriv (DistanceCone.profile 1) (s q) ≠ 0 ∧
        deriv (DistanceCone.profile 4) (s q) ≠ 0 ∧
        DistanceCone.profile 9 (s q) ≠ 0) := by
  let F : ℝ → ℝ := fun t =>
    DistanceCone.wronskian (DistanceCone.profile 4) (DistanceCone.profile 1) t *
    deriv (DistanceCone.profile 1) t *
    deriv (DistanceCone.profile 4) t *
    DistanceCone.profile 9 t
  have hFa : ∀ t, AnalyticAt ℝ F t := fun t =>
    (((DistanceCone.analytic_wronskian 4 1 t).mul (analytic_deriv_profile 1 t)).mul
      (analytic_deriv_profile 4 t)).mul (DistanceCone.analytic_profile 9 t)
  have hF0 : F 0 ≠ 0 := by
    simp only [F, DistanceCone.wronskian_zero, DistanceCone.deriv_profile_zero,
      DistanceCone.profile_zero]
    norm_num
  obtain ⟨t, ht, hFt⟩ := DistanceCone.nonzero_of_analytic hFa hF0
    (I := Ioo (19 / 10 : ℝ) (21 / 10 : ℝ)) isOpen_Ioo ⟨2, by norm_num⟩
  have ht_pos : 0 < t := by linarith [ht.1]
  have ht_lo : (19 / 10 : ℝ) < t := ht.1
  let p : Point := ![√(t / 2), √(t / 2), 1]
  have hp_up : p ∈ upper := by
    change 0 < √(t / 2); exact Real.sqrt_pos.mpr (by linarith)
  have hsp : s p = t := by
    change √(t / 2) ^ 2 + √(t / 2) ^ 2 = t
    rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ t / 2)]; ring
  have hphi_p : phi p = Real.pi / 4 := by
    rw [phi_eq_arctan hp_up]
    change Real.pi / 2 - Real.arctan (√(t / 2) / √(t / 2)) = Real.pi / 4
    have hne : √(t / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [div_self hne, Real.arctan_one]; ring
  have hhp : h p ≠ 0 := by
    change phi p * 1 ≠ 0; rw [hphi_p, mul_one]; linarith [Real.pi_pos]
  have hDp : D (nVec p) normH p ≠ 0 := by
    rw [D_n_normH hp_up, hsp, hphi_p]
    change 4 * (1 ^ 2 / t - (Real.pi / 4) ^ 2) ≠ 0
    have h1 : 1 / t < 10 / 19 := by
      rw [div_lt_div_iff₀ ht_pos (by norm_num)]; linarith
    have h2 : (9 / 16 : ℝ) < (Real.pi / 4) ^ 2 := by
      have := Real.pi_gt_three; nlinarith
    linarith
  have hW_ne : DistanceCone.wronskian (DistanceCone.profile 4) (DistanceCone.profile 1) (s p) ≠ 0 := by
    rw [hsp]; intro he; apply hFt; simp [F, he]
  have hd1_ne : deriv (DistanceCone.profile 1) (s p) ≠ 0 := by
    rw [hsp]; intro he; apply hFt; simp [F, he]
  have hd4_ne : deriv (DistanceCone.profile 4) (s p) ≠ 0 := by
    rw [hsp]; intro he; apply hFt; simp [F, he]
  have hp9_ne : DistanceCone.profile 9 (s p) ≠ 0 := by
    rw [hsp]; intro he; apply hFt; simp [F, he]
  have hgood : {q : Point | q ∈ upper ∧ q 2 ≠ 0 ∧ h q ≠ 0 ∧ D (nVec q) normH q ≠ 0 ∧
      DistanceCone.wronskian (DistanceCone.profile 4) (DistanceCone.profile 1) (s q) ≠ 0 ∧
      deriv (DistanceCone.profile 1) (s q) ≠ 0 ∧
      deriv (DistanceCone.profile 4) (s q) ≠ 0 ∧
      DistanceCone.profile 9 (s q) ≠ 0} ∈ 𝓝 p := by
    have hU := upper_open.eventually_mem hp_up
    have hz := ((anaCoord (A := id) analyticAt_id 2).continuousAt).eventually_ne
      (show p 2 ≠ 0 by norm_num [p])
    have hh := (analytic_h hp_up).continuousAt.eventually_ne hhp
    have hD := (D_n_normH_ana upper_open subset_rfl hp_up).continuousAt.eventually_ne hDp
    have hW := (AnalyticAt.comp (g := DistanceCone.wronskian _ _) (f := s)
      (DistanceCone.analytic_wronskian 4 1 (s p)) (analytic_s p)).continuousAt.eventually_ne hW_ne
    have h1 := (AnalyticAt.comp (g := deriv (DistanceCone.profile 1)) (f := s)
      (analytic_deriv_profile 1 (s p)) (analytic_s p)).continuousAt.eventually_ne hd1_ne
    have h4 := (AnalyticAt.comp (g := deriv (DistanceCone.profile 4)) (f := s)
      (analytic_deriv_profile 4 (s p)) (analytic_s p)).continuousAt.eventually_ne hd4_ne
    have h9 := (AnalyticAt.comp (g := DistanceCone.profile 9) (f := s)
      (DistanceCone.analytic_profile 9 (s p)) (analytic_s p)).continuousAt.eventually_ne hp9_ne
    filter_upwards [hU, hz, hh, hD, hW, h1, h4, h9] with q hqu hqz hqh hqD hqW hq1 hq4 hq9
    exact ⟨hqu, hqz, hqh, hqD, hqW, hq1, hq4, hq9⟩
  obtain ⟨R, hR, hball⟩ := Taylor.room isOpen_interior (mem_interior_iff_mem_nhds.mpr hgood)
  exact ⟨p, R, hR, fun q hq => (interior_subset (hball q hq (mem_ball hR))).1,
    fun q hq => (interior_subset (hball q hq (mem_ball hR))).2⟩

private lemma nonconstant_of_grad_ne {B : Set Point} (ho : IsOpen B) {f : Scalar} {p : Point}
    (hp : p ∈ B) (hf : gradient f p ≠ 0) : ¬ Constant B f := by
  rintro ⟨k, hk⟩
  apply hf
  funext i
  change coordinate i f p = 0
  have hev : f =ᶠ[𝓝 p] fun _ => k := (ho.eventually_mem hp).mono hk
  have hlin : Tendsto (Function.update p i) (𝓝 (p i)) (𝓝 p) := by
    have : Continuous (Function.update p i) :=
      continuous_pi fun j => by by_cases hj : j = i <;> simp [hj, Function.update] <;> fun_prop
    have ht := (this.continuousAt (x := p i)).tendsto
    rwa [Function.update_eq_self] at ht
  exact coordinate_of_deriv ((hasDerivAt_const (p i) k).congr_of_eventuallyEq
    ((hlin.eventually hev).mono fun _ ht => ht))

/-- Branches 84 (`c₀ = 1`) and 83 (`c₀ = 0`) of Remark `rem:m2-dag-examples`:
`(I_0(ρ) φ z, I_0(2ρ) φ z, c₀)` with eigenvalues `(1, 4, 0)`, rank-two pair `(a, b)`,
and constant third mode. -/
theorem branch84 (c₀ : ℝ) :
    ∃ (p : Point) (R : ℝ), 0 < R ∧
      let B := ball p R
      let a := modeH 1
      let b := modeH 4
      let c : Scalar := fun _ => c₀
      B ⊆ upper ∧
      Triple B a b c 1 4 0 ∧
      (∀ q ∈ B, regular a b q) ∧
      (∀ q ∈ B, wedge a b q = 0) ∧
      pairRank B a b = 2 ∧
      ¬ Constant B a ∧ ¬ Constant B b ∧ Constant B c ∧
      Belongs B a b c .constant := by
  obtain ⟨p, R, hR, hBu, hgood⟩ := exists_center
  let B := ball p R
  have hBo : IsOpen B := open_ball p R
  have hp : p ∈ B := mem_ball hR
  have hreg : ∀ q ∈ B, regular (modeH 1) (modeH 4) q := fun q hq he => by
    have hg := hgood q hq
    change tangent (modeH 1) (modeH 4) q = 0 at he
    rw [tangent_modeH 1 4 (hBu hq)] at he
    have := congrFun he 2
    simp only [Pi.smul_apply, smul_eq_mul, nVec, Matrix.cons_val, Pi.zero_apply] at this
    exact mul_ne_zero (mul_ne_zero hg.2.1 hg.2.2.2.1) (mul_ne_zero two_ne_zero hg.1)
      (by linarith)
  have ht : Triple B (modeH 1) (modeH 4) (fun _ => c₀) 1 4 0 :=
    ⟨by norm_num, eigen_modeH 1 hBu, eigen_modeH 4 hBu,
      ⟨fun _ _ => contDiffWithinAt_const, fun _ _ => by simp [laplacian, coordinate]⟩,
      fun q hq => plane_of_regular (hreg q hq) (r := 0) (s := 0)
        (by funext i; simp [gradient, coordinate])⟩
  obtain ⟨hw, hf⟩ := first_modeH hBo hBu 1 4
  have hfnz : HasNonzero B (first (modeH 1) (modeH 4)) :=
    ⟨p, hp, hf hp (hgood p hp).2.1 (hgood p hp).2.2.2.1 (hgood p hp).2.2.1⟩
  have hrk : pairRank B (modeH 1) (modeH 4) = 2 := by
    have hwn : ¬ HasNonzero B (wedge (modeH 1) (modeH 4)) := fun ⟨q, hq, hn⟩ => hn (hw q hq)
    have hvn : ¬ HasNonzero B (volume (modeH 1) (modeH 4)) :=
      fun ⟨q, hq, hn⟩ => volume_wedge hn (hw q hq)
    simp [pairRank, hfnz, hwn, hvn]
  have hna : ¬ Constant B (modeH 1) := nonconstant_of_grad_ne hBo hp fun hz =>
    hreg p hp (by change gradient (modeH 1) p ⨯₃ _ = 0; simp [hz])
  have hnb : ¬ Constant B (modeH 4) := nonconstant_of_grad_ne hBo hp fun hz =>
    hreg p hp (by change _ ⨯₃ gradient (modeH 4) p = 0; simp [hz])
  exact ⟨p, R, hR, hBu, ht, hreg, hw, hrk, hna, hnb, ⟨c₀, fun _ _ => rfl⟩,
    Or.inr (Or.inr ⟨c₀, fun _ _ => rfl⟩)⟩

/-- Branch 85 of Remark `rem:m2-dag-examples`: `(I_0(ρ), I_0(2ρ), I_0(3ρ) φ z)` with
eigenvalues `(1, 4, 9)`, dependent pair `(a, b)`, `Belongs ... .dependent`, and
rank-two mixed pairs `(a, c)` and `(b, c)`. -/
theorem branch85 :
    ∃ (p : Point) (R : ℝ), 0 < R ∧
      let B := ball p R
      let a := modeS 1
      let b := modeS 4
      let c := modeH 9
      B ⊆ upper ∧
      Triple B a b c 1 4 9 ∧
      ¬ Active B a b ∧
      pairRank B a b = 1 ∧
      pairRank B a c = 2 ∧
      pairRank B b c = 2 ∧
      Varying B a b c ∧
      Belongs B a b c .dependent := by
  obtain ⟨p, R, hR, hBu, hgood⟩ := exists_center
  let B := ball p R
  have hBo : IsOpen B := open_ball p R
  have hp : p ∈ B := mem_ball hR
  have hreg_ac : ∀ q ∈ B, regular (modeS 1) (modeH 9) q := fun q hq he => by
    have hg := hgood q hq
    change tangent (modeS 1) (modeH 9) q = 0 at he
    rw [tangent_modeSH 1 9 (hBu hq)] at he
    have := congrFun he 2
    simp only [Pi.smul_apply, smul_eq_mul, nVec, Matrix.cons_val, Pi.zero_apply] at this
    exact mul_ne_zero (mul_ne_zero hg.2.2.2.2.1 hg.2.2.2.2.2.2)
      (mul_ne_zero two_ne_zero hg.1) (by linarith)
  have hreg_bc : ∀ q ∈ B, regular (modeS 4) (modeH 9) q := fun q hq he => by
    have hg := hgood q hq
    change tangent (modeS 4) (modeH 9) q = 0 at he
    rw [tangent_modeSH 4 9 (hBu hq)] at he
    have := congrFun he 2
    simp only [Pi.smul_apply, smul_eq_mul, nVec, Matrix.cons_val, Pi.zero_apply] at this
    exact mul_ne_zero (mul_ne_zero hg.2.2.2.2.2.1 hg.2.2.2.2.2.2)
      (mul_ne_zero two_ne_zero hg.1) (by linarith)
  have ht : Triple B (modeS 1) (modeS 4) (modeH 9) 1 4 9 := by
    refine ⟨by norm_num, eigen_modeS 1 B, eigen_modeS 4 B, eigen_modeH 9 hBu, fun q hq => ?_⟩
    have hperm : ({gradient (modeS 1) q, gradient (modeS 4) q, gradient (modeH 9) q} : Set Point) =
        {gradient (modeS 1) q, gradient (modeH 9) q, gradient (modeS 4) q} := by
      ext; simp [or_comm, or_left_comm]
    unfold planeRank
    rw [hperm]
    exact plane_of_regular (hreg_ac q hq)
      (r := deriv (DistanceCone.profile 4) (s q) / deriv (DistanceCone.profile 1) (s q))
      (s := 0) (by
        rw [grad_modeS 4 q, grad_modeS 1 q, zero_smul, add_zero, smul_smul,
          div_mul_cancel₀ _ (hgood q hq).2.2.2.2.1])
  have hinact : ¬ Active B (modeS 1) (modeS 4) := fun ⟨q, _, hq⟩ => by
    apply hq
    change gradient (modeS 1) q ⨯₃ gradient (modeS 4) q = 0
    rw [grad_modeS 1 q, grad_modeS 4 q, map_smul, map_smul, LinearMap.smul_apply,
      cross_self, smul_zero, smul_zero]
  have hrk_ab : pairRank B (modeS 1) (modeS 4) = 1 := pair_inactive hinact
  obtain ⟨hw_ac, hf_ac⟩ := first_modeSH hBo hBu 1 9
  have hrk_ac : pairRank B (modeS 1) (modeH 9) = 2 := by
    have hfnz : HasNonzero B (first (modeS 1) (modeH 9)) :=
      ⟨p, hp, hf_ac hp (hgood p hp).2.2.2.2.1 (hgood p hp).2.2.2.2.2.2 (hgood p hp).2.2.1⟩
    have hwn : ¬ HasNonzero B (wedge (modeS 1) (modeH 9)) := fun ⟨q, hq, hn⟩ => hn (hw_ac q hq)
    have hvn : ¬ HasNonzero B (volume (modeS 1) (modeH 9)) :=
      fun ⟨q, hq, hn⟩ => volume_wedge hn (hw_ac q hq)
    simp [pairRank, hfnz, hwn, hvn]
  obtain ⟨hw_bc, hf_bc⟩ := first_modeSH hBo hBu 4 9
  have hrk_bc : pairRank B (modeS 4) (modeH 9) = 2 := by
    have hfnz : HasNonzero B (first (modeS 4) (modeH 9)) :=
      ⟨p, hp, hf_bc hp (hgood p hp).2.2.2.2.2.1 (hgood p hp).2.2.2.2.2.2 (hgood p hp).2.2.1⟩
    have hwn : ¬ HasNonzero B (wedge (modeS 4) (modeH 9)) := fun ⟨q, hq, hn⟩ => hn (hw_bc q hq)
    have hvn : ¬ HasNonzero B (volume (modeS 4) (modeH 9)) :=
      fun ⟨q, hq, hn⟩ => volume_wedge hn (hw_bc q hq)
    simp [pairRank, hfnz, hwn, hvn]
  have hna : ¬ Constant B (modeS 1) := nonconstant_of_grad_ne hBo hp fun hz =>
    hreg_ac p hp (by change gradient (modeS 1) p ⨯₃ _ = 0; simp [hz])
  have hnb : ¬ Constant B (modeS 4) := nonconstant_of_grad_ne hBo hp fun hz =>
    hreg_bc p hp (by change gradient (modeS 4) p ⨯₃ _ = 0; simp [hz])
  have hnc : ¬ Constant B (modeH 9) := nonconstant_of_grad_ne hBo hp fun hz =>
    hreg_ac p hp (by change _ ⨯₃ gradient (modeH 9) p = 0; simp [hz])
  have hvar : Varying B (modeS 1) (modeS 4) (modeH 9) := ⟨hna, hnb, hnc⟩
  exact ⟨p, R, hR, hBu, ht, hinact, hrk_ab, hrk_ac, hrk_bc, hvar,
    ⟨hvar, fun hi => hinact hi.1⟩⟩

end Dag

end Heat.Helmholtz.Witness
