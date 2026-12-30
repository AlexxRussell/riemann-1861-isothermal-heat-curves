module

public import Heat.Flows.ParabolicSupportGlobal
public import Heat.Flows.SurfaceEtale

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology ContDiff

namespace Moving.Spatial.Parabolic
open Heat.Helmholtz Transnormal Transnormal.Translation Quadratic

/-- A unit Cartesian direction whose directional derivative maps every
analytic function basic on connected arcs of `(a, b)` to another such
function. -/
def Translates (B : Set Point) (a b : Scalar) (v : Point) : Prop :=
  v ⬝ᵥ v = 1 ∧
  ∀ f : Scalar, AnalyticOnNhd ℝ f B → basicOnArcs a b B f → basicOnArcs a b B (D v f)

/-- Weaker system-level invariance: `D v (u t)` is basic on connected
arcs of `(a, b)` for every snapshot `t ∈ I`. -/
def TranslatesSystem (B : Set Point) (I : Set ℝ) (a b : Scalar) (u : ℝ → Scalar) (v : Point) : Prop :=
  v ⬝ᵥ v = 1 ∧ ∀ t ∈ I, basicOnArcs a b B (D v (u t))

private lemma ana_proj (i : Fin 3) (x : Point) : AnalyticAt ℝ (fun y : Point => y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.analyticAt

private lemma ana_r2 (x : Point) : AnalyticAt ℝ (fun y : Point => y 0 ^ 2 + y 1 ^ 2) x :=
  (anaAdd (anaMul (ana_proj 0 x) (ana_proj 0 x)) (anaMul (ana_proj 1 x) (ana_proj 1 x))).congr
    (Eventually.of_forall fun y => by simp [sq])

private lemma ana_exp_lin (k : ℝ) (x : Point) : AnalyticAt ℝ (fun y : Point => exp (-k * y 2)) x :=
  ((contDiff_exp (n := ω)).contDiffAt.comp x
    ((anaMul (analyticAt_const (v := -k)) (ana_proj 2 x)).contDiffAt (n := ω))).analyticAt

private lemma ana_log_comp {f : Scalar} {x : Point} (hf : AnalyticAt ℝ f x) (hp : 0 < f x) :
    AnalyticAt ℝ (fun y => log (f y)) x :=
  ((contDiffAt_log.mpr hp.ne').comp x (hf.contDiffAt (n := ω))).analyticAt

private lemma Z_eq_dot {a b f : Scalar} {x : Point} (hf : AnalyticAt ℝ f x) :
    Z a b f x = Heat.Helmholtz.tangent a b x ⬝ᵥ gradient f x := by
  change D (Heat.Helmholtz.tangent a b x) f x = _
  rw [D_grad _ hf, dotProduct_comm]

private lemma grad_add' {f g : Scalar} {x : Point}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  funext i
  exact ((partial_at' hf.differentiableAt i).fun_add (partial_at' hg.differentiableAt i)).deriv

private lemma grad_smul' (c : ℝ) {f : Scalar} {x : Point} (hf : AnalyticAt ℝ f x) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  funext i
  exact ((partial_at' hf.differentiableAt i).const_mul c).deriv

private lemma grad_mul' {f g : Scalar} {x : Point}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  funext i
  have h := ((partial_at' hf.differentiableAt i).fun_mul (partial_at' hg.differentiableAt i)).deriv
  change deriv (fun t => f (Function.update x i t) * g (Function.update x i t)) (x i) =
    f x * coordinate i g x + g x * coordinate i f x
  rw [show f (Function.update x i (x i)) = f x by rw [Function.update_eq_self],
      show g (Function.update x i (x i)) = g x by rw [Function.update_eq_self]] at h
  linarith

private lemma conformal_plane_eq (x : Point) :
    Conformal.plane x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Conformal.plane,Hol.coords,pair,Heat.Weighted.X,Polar.second]

private lemma ana_plane (x : Point) : AnalyticAt ℝ Conformal.plane x := by
  have he : Conformal.plane = fun y : Point =>
      Complex.ofRealCLM (y 0) + Complex.ofRealCLM (y 1) * Complex.I := by
    funext y; exact conformal_plane_eq y
  rw [he]
  have h0 : ContDiffAt ℝ ω (fun y : Point => Complex.ofRealCLM (y 0)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((ana_proj 0 x).contDiffAt (n := ω))
  have h1 : ContDiffAt ℝ ω (fun y : Point => Complex.ofRealCLM (y 1) * Complex.I) x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x ((ana_proj 1 x).contDiffAt (n := ω))).mul
      contDiffAt_const
  exact (h0.add h1).analyticAt

private lemma ana_realOf {g : ℂ → ℂ} {x : Point} (hg : AnalyticAt ℂ g (Conformal.plane x)) :
    AnalyticAt ℝ (Conformal.realOf g) x := by
  have hc : ContDiffAt ℝ ω (g ∘ Conformal.plane) x :=
    ((hg.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ω)).comp x ((ana_plane x).contDiffAt (n := ω))
  exact (Complex.reCLM.contDiff.contDiffAt.comp x hc).analyticAt

private lemma plane_deriv_cf (g : ℂ → ℂ) (x : Point) (hg : AnalyticAt ℂ g (Conformal.plane x)) :
    coordinate 0 (Conformal.realOf g) x = (deriv g (Conformal.plane x)).re ∧
    coordinate 1 (Conformal.realOf g) x = -(deriv g (Conformal.plane x)).im ∧
    coordinate 2 (Conformal.realOf g) x = 0 := by
  have hdg := hg.differentiableAt.hasDerivAt
  have hp0 : HasDerivAt (fun t : ℝ => Conformal.plane (Function.update x 0 t)) (1 : ℂ) (x 0) := by
    have he : (fun t : ℝ => Conformal.plane (Function.update x 0 t)) =
        fun t : ℝ => (t : ℂ) + (x 1 : ℂ) * Complex.I := by
      funext t; rw [conformal_plane_eq]; simp
    rw [he]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x 0)).add_const ((x 1 : ℂ) * Complex.I)
  have hp1 : HasDerivAt (fun t : ℝ => Conformal.plane (Function.update x 1 t)) Complex.I (x 1) := by
    have he : (fun t : ℝ => Conformal.plane (Function.update x 1 t)) =
        fun t : ℝ => (x 0 : ℂ) + (t : ℂ) * Complex.I := by
      funext t; rw [conformal_plane_eq]; simp
    rw [he]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x 1)).mul_const Complex.I).const_add (x 0 : ℂ)
  have h0 : HasDerivAt (fun t : ℝ => (g (Conformal.plane (Function.update x 0 t))).re)
      ((deriv g (Conformal.plane x)).re) (x 0) := by
    have hc := (hdg.scomp (x 0) (by simpa [Function.update_eq_self] using hp0))
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x 0) hc
    exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by change (1 • deriv g (Conformal.plane x)).re = _; rw [one_smul])
  have h1 : HasDerivAt (fun t : ℝ => (g (Conformal.plane (Function.update x 1 t))).re)
      (-(deriv g (Conformal.plane x)).im) (x 1) := by
    have hc := (hdg.scomp (x 1) (by simpa [Function.update_eq_self] using hp1))
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x 1) hc
    exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
      (by change (Complex.I • deriv g (Conformal.plane x)).re = _; simp [Complex.mul_re])
  have h2 : HasDerivAt (fun t : ℝ => Conformal.realOf g (Function.update x 2 t)) 0 (x 2) := by
    have he : (fun t : ℝ => Conformal.realOf g (Function.update x 2 t)) =
        fun _ => Conformal.realOf g x := by
      funext t; change (g (Conformal.plane _)).re = (g (Conformal.plane x)).re
      rw [conformal_plane_eq,conformal_plane_eq]; simp
    rw [he]; exact hasDerivAt_const _ _
  exact ⟨h0.deriv,h1.deriv,h2.deriv⟩

private lemma Z_eq_zero_of_basicOnArcs {U : Set Point} {a b f : Scalar} {p : Point}
    (hUo : IsOpen U) (ha : AnalyticOnNhd ℝ a U) (hb : AnalyticOnNhd ℝ b U)
    (hf : AnalyticOnNhd ℝ f U) (hbas : basicOnArcs a b U f) (hp : p ∈ U) :
    Z a b f p = 0 :=
  (to_basic hUo ha hb hf hp hbas).zero

private lemma translates_of_projects {U : Set Point} {r s : Scalar} {v : Point}
    (hv : Projects U r s v) :
    ∃ w : Point, Translates U r s w := by
  have hpos : 0 < v ⬝ᵥ v := dot_pos hv.ne
  let c : ℝ := √(v ⬝ᵥ v)
  have hc : 0 < c := sqrt_pos.mpr hpos
  let w : Point := c⁻¹ • v
  have hw_unit : w ⬝ᵥ w = 1 := by
    simp only [w,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    have hsq : c * c = v ⬝ᵥ v := Real.mul_self_sqrt hpos.le
    field_simp [hc.ne']
    linarith
  refine ⟨w,hw_unit,fun f hf hbas p hp x hx y hy => ?_⟩
  have heq (z : Point) (hz : z ∈ U) : D w f z = c⁻¹ * D v f z := by
    rw [D_grad w (hf z hz),D_grad v (hf z hz),show w = c⁻¹ • v from rfl,
      dotProduct_smul,smul_eq_mul]
  rw [heq x (on_arc hx).1,heq y (on_arc hy).1,hv.action f hf hbas p hp x hx y hy]

/-- Transfer `D w (u t)` arc-basicity from `(a, b)` to a local label pair
`(f, g)` related by `pair f g = pair (a ∘ R.act) (b ∘ R.act)` (same
fibres) via a spanning snapshot pair `(u t₁, u t₂)`. -/
private lemma basic_of_system_pair {U : Set Point} {I : Set ℝ} {a b f g : Scalar}
    {u : ℝ → Scalar} {w : Point}
    (hsys : Snapshot.System U I a b u) (hf : AnalyticOnNhd ℝ f U)
    (hg : AnalyticOnNhd ℝ g U) (hreg : ∀ x ∈ U, regular f g x)
    (harc : ∀ p ∈ U, arc f g U p = arc a b U p)
    (hw : TranslatesSystem U I a b u w) :
    basicOnArcs f g U (D w f) ∧ basicOnArcs f g U (D w g) := by
  have hsingle (φ : Scalar) (hφ : AnalyticOnNhd ℝ φ U)
      (hφ_bas : basicOnArcs a b U φ) : basicOnArcs f g U (D w φ) := by
    have hZ (p : Point) (hp : p ∈ U) : Z f g (D w φ) p = 0 := by
      obtain ⟨t₁,ht₁,t₂,ht₂,hrp⟩ := Snapshot.spanning_pair (hsys.spans p hp)
      have h1 := hsys.analytic t₁ ht₁
      have h2 := hsys.analytic t₂ ht₂
      obtain ⟨σ,hσ_ana,hσp,hσr⟩ := Snapshot.analytic_pair_section (h1 p hp) (h2 p hp) hrp
      let U₀ : Set Point := {z ∈ U | regular (u t₁) (u t₂) z}
      have hU₀o : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun z hz =>
        Filter.inter_mem (hsys.dom.mem_nhds hz.1)
          ((anaTangent (h1 z hz.1) (h2 z hz.1)).continuousAt.eventually_ne hz.2)
      have hch₀ : Snapshot.Chart U₀ (u t₁) (u t₂) :=
        ⟨hU₀o,fun z hz => (h1 z hz.1).contDiffAt,
          fun z hz => (h2 z hz.1).contDiffAt,fun _ hz => hz.2⟩
      obtain ⟨N,hN,hN_same⟩ := hch₀.near_diagonal ⟨hp,hrp⟩
      let Φ : Labels → ℝ := φ ∘ σ
      have hΦ_ana : AnalyticAt ℝ Φ (pair (u t₁) (u t₂) p) :=
        AnalyticAt.comp (g := φ) (f := σ) (by rw [hσp]; exact hφ p hp) hσ_ana
      have hφ_eq : φ =ᶠ[𝓝 p] Φ ∘ pair (u t₁) (u t₂) := by
        have hpc := pair_continuous (h1 p hp).continuousAt (h2 p hp).continuousAt
        filter_upwards [hU₀o.mem_nhds ⟨hp,hrp⟩,hN,
          hpc.eventually (hσ_ana.continuousAt.eventually (by rw [hσp]; exact Filter.inter_mem (hU₀o.mem_nhds ⟨hp,hrp⟩) hN)),
          hpc.eventually hσr] with z hzU₀ hzN hσ_in hσ_eq
        have hch := hsys.toChart.change (hsys.smooth ht₁) (hsys.smooth ht₂)
          (hsys.basic t₁ ht₁) (hsys.basic t₂ ht₂) hzU₀.1 hzU₀.2
        have ha1 : σ (pair (u t₁) (u t₂) z) ∈ arc (u t₁) (u t₂) U₀ z :=
          hN_same z hzN _ hσ_in.2 hσ_eq.symm
        have ha2 : σ (pair (u t₁) (u t₂) z) ∈ arc a b U z := by
          rw [hch.1]; exact Snapshot.arc_subset (fun _ (hq : _ ∈ U₀) => hq.1) hzU₀ ha1
        exact hφ_bas z hzU₀.1 z (mem_arc a b hzU₀.1) _ ha2
      let c₁ : Scalar := fun z => fderiv ℝ Φ (pair (u t₁) (u t₂) z) e₁
      let c₂ : Scalar := fun z => fderiv ℝ Φ (pair (u t₁) (u t₂) z) e₂
      have hc_ana (v : Labels) : AnalyticAt ℝ (fun z => fderiv ℝ Φ (pair (u t₁) (u t₂) z) v) p := by
        have hΦd : ContDiffAt ℝ ω (fun q => fderiv ℝ Φ q v) (pair (u t₁) (u t₂) p) :=
          ((hΦ_ana.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
        have hp_c : ContDiffAt ℝ ω (pair (u t₁) (u t₂)) p :=
          contDiffAt_pi.mpr fun i => by
            fin_cases i
            · exact (h1 p hp).contDiffAt (n := ω)
            · exact (h2 p hp).contDiffAt (n := ω)
        exact (hΦd.comp p hp_c).analyticAt
      have hc_bas (v : Labels) : ∀ᶠ z in 𝓝 p, Z f g (fun y => fderiv ℝ Φ (pair (u t₁) (u t₂) y) v) z = 0 := by
        have hΦd : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) p),
            AnalyticAt ℝ (fun q' => fderiv ℝ Φ q' v) q :=
          ((hΦ_ana.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
            |>.analyticAt.eventually_analyticAt
        have hpc := pair_continuous (h1 p hp).continuousAt (h2 p hp).continuousAt
        filter_upwards [hsys.dom.mem_nhds hp,hpc.eventually hΦd] with z hz hdz
        have h1z := h1 z hz; have h2z := h2 z hz
        have hZ1 : Z f g (u t₁) z = 0 :=
          Z_eq_zero_of_basicOnArcs hsys.dom hf hg h1
            (fun q hq x hx y hy => hsys.basic t₁ ht₁ q hq x
              (show x ∈ arc a b U q by rw [← harc q hq]; exact hx) y
              (show y ∈ arc a b U q by rw [← harc q hq]; exact hy)) hz
        have hZ2 : Z f g (u t₂) z = 0 :=
          Z_eq_zero_of_basicOnArcs hsys.dom hf hg h2
            (fun q hq x hx y hy => hsys.basic t₂ ht₂ q hq x
              (show x ∈ arc a b U q by rw [← harc q hq]; exact hx) y
              (show y ∈ arc a b U q by rw [← harc q hq]; exact hy)) hz
        have hpz : AnalyticAt ℝ (pair (u t₁) (u t₂)) z :=
          (contDiffAt_pi.mpr fun i => by
            fin_cases i
            · exact h1z.contDiffAt (n := ω)
            · exact h2z.contDiffAt (n := ω)).analyticAt
        change Z f g ((fun q' => fderiv ℝ Φ q' v) ∘ pair (u t₁) (u t₂)) z = 0
        rw [Z_eq_dot (hdz.comp hpz)]
        rw [grad_chain h1z.differentiableAt h2z.differentiableAt hdz.differentiableAt,
          dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
          ← Z_eq_dot h1z, ← Z_eq_dot h2z, hZ1, hZ2,
          mul_zero,mul_zero,add_zero]
      have hD_eq : D w φ =ᶠ[𝓝 p] fun z => c₁ z * D w (u t₁) z + c₂ z * D w (u t₂) z := by
        have hpc := pair_continuous (h1 p hp).continuousAt (h2 p hp).continuousAt
        filter_upwards [hsys.dom.mem_nhds hp,eventually_eventually_nhds.mpr hφ_eq,
          hpc.eventually hΦ_ana.eventually_analyticAt] with z hz heq hΦz
        rw [D_congr w (show φ =ᶠ[𝓝 z] Φ ∘ pair (u t₁) (u t₂) from heq),
          D_grad w (hΦz.comp (contDiffAt_pi.mpr fun i => by
            fin_cases i
            · exact (h1 z hz).contDiffAt (n := ω)
            · exact (h2 z hz).contDiffAt (n := ω)).analyticAt),
          grad_chain (h1 z hz).differentiableAt (h2 z hz).differentiableAt hΦz.differentiableAt,
          add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
          ← D_grad w (h1 z hz),← D_grad w (h2 z hz)]
      have hDu1 : Z f g (D w (u t₁)) p = 0 :=
        Z_eq_zero_of_basicOnArcs hsys.dom hf hg (fun y hy => anaD (h1 y hy) w)
          (fun q hq x hx y hy => hw.2 t₁ ht₁ q hq x
            (show x ∈ arc a b U q by rw [← harc q hq]; exact hx) y
            (show y ∈ arc a b U q by rw [← harc q hq]; exact hy)) hp
      have hDu2 : Z f g (D w (u t₂)) p = 0 :=
        Z_eq_zero_of_basicOnArcs hsys.dom hf hg (fun y hy => anaD (h2 y hy) w)
          (fun q hq x hx y hy => hw.2 t₂ ht₂ q hq x
            (show x ∈ arc a b U q by rw [← harc q hq]; exact hx) y
            (show y ∈ arc a b U q by rw [← harc q hq]; exact hy)) hp
      rw [Z_eq_dot (anaD (hφ p hp) w),grad_congr hD_eq,
        grad_add' (anaMul (hc_ana e₁) (anaD (h1 p hp) w)) (anaMul (hc_ana e₂) (anaD (h2 p hp) w)),
        grad_mul' (hc_ana e₁) (anaD (h1 p hp) w),
        grad_mul' (hc_ana e₂) (anaD (h2 p hp) w)]
      simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
      rw [← Z_eq_dot (hc_ana e₁), ← Z_eq_dot (hc_ana e₂),
          ← Z_eq_dot (anaD (h1 p hp) w), ← Z_eq_dot (anaD (h2 p hp) w),
          (hc_bas e₁).self_of_nhds,(hc_bas e₂).self_of_nhds,hDu1,hDu2]
      ring
    intro p hp
    have hregA : RegularArc f g U p :=
      ⟨hsys.dom,hp,hf,hg,fun _ hz => hreg _ (on_arc hz).1⟩
    have hc := hregA.constant (f := D w φ) (fun _ hz => anaD (hφ _ (on_arc hz).1) w)
      (fun _ hz => hZ _ (on_arc hz).1)
    exact fun x hx y hy => (hc x hx).trans (hc y hy).symm
  refine ⟨hsingle f hf fun p hp x hx y hy => by
            have hx' : x ∈ arc f g U p := by rw [harc p hp]; exact hx
            have hy' : y ∈ arc f g U p := by rw [harc p hp]; exact hy
            exact (on_arc hx').2.1.trans (on_arc hy').2.1.symm,
          hsingle g hg fun p hp x hx y hy => by
            have hx' : x ∈ arc f g U p := by rw [harc p hp]; exact hx
            have hy' : y ∈ arc f g U p := by rw [harc p hp]; exact hy
            exact (on_arc hx').2.2.trans (on_arc hy').2.2.symm⟩

/-- Uniqueness of the unit translation vector `± north` for the third
translation family (`Conformal.level`, `Conformal.label`). -/
private lemma conformal_unique_dir {U : Set Point} {d k : ℝ} {D' : ℂ} {F ζ : ℂ → ℂ}
    {w : Point} (hU : Conformal.Inverse U d k D' F ζ) (hne : U.Nonempty)
    (hw_unit : w ⬝ᵥ w = 1)
    (hw_bas : basicOnArcs (Conformal.level ζ) (Conformal.label D' k ζ) U (D w (Conformal.level ζ))) :
    w = Motion.north ∨ w = -Motion.north := by
  have hB : Conformal.Branch U d k D' ζ := hU.branch
  obtain ⟨p,hp⟩ := hne
  let a := Conformal.level ζ
  let b := Conformal.label D' k ζ
  let S : ℂ → ℂ := Conformal.symbol D' k ∘ ζ
  have hS_ana : AnalyticAt ℂ S (Conformal.plane p) :=
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp).comp (hB.analytic p hp)
  have hS_deriv : deriv S (Conformal.plane p) ≠ 0 := by
    have h1 := (Conformal.symbol_deriv D' k (ζ (Conformal.plane p))).comp
      (Conformal.plane p) (hB.analytic p hp).differentiableAt.hasDerivAt
    rw [h1.deriv]
    refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hB.frequency)
      (Conformal.symbol_nonzero hB.amplitude k _)) ?_
    rw [hB.slope p hp]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hB.scale.ne') (Complex.exp_ne_zero _)
  let wc : ℂ := ⟨w 0, w 1⟩
  let α : ℂ → ℂ := fun z => wc * (d : ℂ) * Complex.exp (S z)
  have hRe_ana (x : Point) (hx : x ∈ U) : AnalyticAt ℝ (Conformal.realOf ζ) x :=
    ana_realOf (hB.analytic x hx)
  have ha_ana : AnalyticOnNhd ℝ a U := fun x hx => anaAdd (ana_proj 2 x) (hRe_ana x hx)
  have hb_ana : AnalyticOnNhd ℝ b U := fun x hx =>
    ana_realOf ((analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp).comp (hB.analytic x hx))
  have hDwa (x : Point) (hx : x ∈ U) :
      D w a x = w 2 + (α (Conformal.plane x)).re := by
    have hζd := plane_deriv_cf ζ x (hB.analytic x hx)
    rw [D_grad w (ha_ana x hx)]
    have hg0 : coordinate 0 a x = (deriv ζ (Conformal.plane x)).re := by
      have hd := ((hasDerivAt_const (x 0) (x 2)).fun_add (partial_at' (hRe_ana x hx).differentiableAt 0)).deriv
      change deriv (fun t => x 2 + Conformal.realOf ζ (Function.update x 0 t)) (x 0) = _
      rw [hd,zero_add]; exact hζd.1
    have hg1 : coordinate 1 a x = -(deriv ζ (Conformal.plane x)).im := by
      have hd := ((hasDerivAt_const (x 1) (x 2)).fun_add (partial_at' (hRe_ana x hx).differentiableAt 1)).deriv
      change deriv (fun t => x 2 + Conformal.realOf ζ (Function.update x 1 t)) (x 1) = _
      rw [hd,zero_add]; exact hζd.2.1
    have hg2 : coordinate 2 a x = 1 := by
      have hid : HasDerivAt (fun t : ℝ => t) 1 (x 2) := hasDerivAt_id (x 2)
      have hd := (hid.fun_add (partial_at' (hRe_ana x hx).differentiableAt 2)).deriv
      change deriv (fun t => t + Conformal.realOf ζ (Function.update x 2 t)) (x 2) = _
      have hz2 : coordinate 2 (Conformal.realOf ζ) x = 0 := hζd.2.2
      rw [hd,hz2,add_zero]
    have hdot : gradient a x ⬝ᵥ w =
        w 0 * (deriv ζ (Conformal.plane x)).re -
        w 1 * (deriv ζ (Conformal.plane x)).im + w 2 := by
      simp [gradient,dotProduct,Fin.sum_univ_three,hg0,hg1,hg2]; ring
    rw [hdot]
    have hα_val : α (Conformal.plane x) = wc * deriv ζ (Conformal.plane x) := by
      simp only [α,S,Function.comp_apply,hB.slope x hx]; ring
    rw [hα_val]; simp [wc,Complex.mul_re]; ring
  have hα_im_zero : ∀ x ∈ U, (α (Conformal.plane x)).im = 0 := by
    intro x hx
    have hZ0 := Z_eq_zero_of_basicOnArcs hU.dom ha_ana hb_ana (fun y hy => anaD (ha_ana y hy) w) hw_bas hx
    have hSx : AnalyticAt ℂ S (Conformal.plane x) :=
      (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp).comp (hB.analytic x hx)
    have hαx : AnalyticAt ℂ α (Conformal.plane x) := analyticAt_const.mul hSx.cexp
    have hα_deriv : deriv α (Conformal.plane x) =
        α (Conformal.plane x) * deriv S (Conformal.plane x) := by
      have h1 := ((hSx.differentiableAt.hasDerivAt.cexp).const_mul (wc * (d : ℂ))).deriv
      simpa [α,mul_assoc] using h1
    have hαd := plane_deriv_cf α x hαx
    have hSd := plane_deriv_cf S x hSx
    have heqD : D w a =ᶠ[𝓝 x] fun y => w 2 + Conformal.realOf α y :=
      Filter.Eventually.mono (hU.dom.mem_nhds hx) fun y hy => hDwa y hy
    have hgradD (i : Fin 3) : coordinate i (D w a) x = coordinate i (Conformal.realOf α) x := by
      have h1 := congrFun (grad_congr heqD) i
      have hReα : AnalyticAt ℝ (Conformal.realOf α) x := ana_realOf hαx
      have h2 := ((hasDerivAt_const (x i) (w 2)).fun_add (partial_at' hReα.differentiableAt i)).deriv
      exact h1.trans (by
        change deriv (fun t => w 2 + Conformal.realOf α (Function.update x i t)) (x i) = _
        rw [h2,zero_add])
    have hga2 : coordinate 2 a x = 1 := by
      have hζd := plane_deriv_cf ζ x (hB.analytic x hx)
      have hid : HasDerivAt (fun t : ℝ => t) 1 (x 2) := hasDerivAt_id (x 2)
      have hd := (hid.fun_add (partial_at' (hRe_ana x hx).differentiableAt 2)).deriv
      change deriv (fun t => t + Conformal.realOf ζ (Function.update x 2 t)) (x 2) = _
      have hz2 : coordinate 2 (Conformal.realOf ζ) x = 0 := hζd.2.2
      rw [hd,hz2,add_zero]
    have hS0 : deriv S (Conformal.plane x) ≠ 0 := by
      have h1 := (Conformal.symbol_deriv D' k (ζ (Conformal.plane x))).comp
        (Conformal.plane x) (hB.analytic x hx).differentiableAt.hasDerivAt
      rw [h1.deriv]
      refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hB.frequency)
        (Conformal.symbol_nonzero hB.amplitude k _)) ?_
      rw [hB.slope x hx]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hB.scale.ne') (Complex.exp_ne_zero _)
    have hnsq : (deriv S (Conformal.plane x)).re ^ 2 + (deriv S (Conformal.plane x)).im ^ 2 ≠ 0 := by
      intro h0
      have hre := sq_nonneg ((deriv S (Conformal.plane x)).re)
      have him := sq_nonneg ((deriv S (Conformal.plane x)).im)
      exact hS0 (Complex.ext
        (by rw [Complex.zero_re]; exact sq_eq_zero_iff.mp (by linarith))
        (by rw [Complex.zero_im]; exact sq_eq_zero_iff.mp (by linarith)))
    have hmul : (α (Conformal.plane x)).im *
        ((deriv S (Conformal.plane x)).re ^ 2 + (deriv S (Conformal.plane x)).im ^ 2) = 0 := by
      rw [Z_eq_dot (anaD (ha_ana x hx) w)] at hZ0
      have hgb0 : gradient b x 0 = (deriv S (Conformal.plane x)).re := hSd.1
      have hgb1 : gradient b x 1 = -(deriv S (Conformal.plane x)).im := hSd.2.1
      have hgb2 : gradient b x 2 = 0 := hSd.2.2
      have hga2' : gradient a x 2 = 1 := hga2
      have hgD0 : gradient (D w a) x 0 = (deriv α (Conformal.plane x)).re := (hgradD 0).trans hαd.1
      have hgD1 : gradient (D w a) x 1 = -(deriv α (Conformal.plane x)).im := (hgradD 1).trans hαd.2.1
      have hgD2 : gradient (D w a) x 2 = 0 := (hgradD 2).trans hαd.2.2
      have ht0 : Heat.Helmholtz.tangent a b x 0 = (deriv S (Conformal.plane x)).im := by
        simp only [Heat.Helmholtz.tangent,crossProduct,LinearMap.mk₂_apply,
          Matrix.cons_val_zero,hga2',hgb1,hgb2]; ring
      have ht1 : Heat.Helmholtz.tangent a b x 1 = (deriv S (Conformal.plane x)).re := by
        simp only [Heat.Helmholtz.tangent,crossProduct,LinearMap.mk₂_apply,
          Matrix.cons_val_one,Matrix.cons_val_zero,hga2',hgb0,hgb2]; ring
      have hre : (deriv α (Conformal.plane x)).re =
          (α (Conformal.plane x)).re * (deriv S (Conformal.plane x)).re -
          (α (Conformal.plane x)).im * (deriv S (Conformal.plane x)).im := by
        rw [hα_deriv,Complex.mul_re]
      have him : (deriv α (Conformal.plane x)).im =
          (α (Conformal.plane x)).re * (deriv S (Conformal.plane x)).im +
          (α (Conformal.plane x)).im * (deriv S (Conformal.plane x)).re := by
        rw [hα_deriv,Complex.mul_im]
      rw [dotProduct,Fin.sum_univ_three,ht0,ht1,hgD0,hgD1,hgD2,hre,him] at hZ0
      linarith
    exact (mul_eq_zero.mp hmul).resolve_right hnsq
  have hα_zero : α (Conformal.plane p) = 0 := by
    have hα_ana : AnalyticAt ℂ α (Conformal.plane p) := analyticAt_const.mul hS_ana.cexp
    have him_ev : ∀ᶠ y in 𝓝 p, (α (Conformal.plane y)).im = 0 :=
      Filter.Eventually.mono (hU.dom.mem_nhds hp) hα_im_zero
    have hc_upd0 : ContinuousAt (fun t : ℝ => Function.update p 0 t) (p 0) :=
      continuousAt_pi.mpr fun i => by
        by_cases h : i = 0
        · subst h; simp only [Function.update_self]; exact continuousAt_id
        · simp only [Function.update_of_ne h]; exact continuousAt_const
    have hc_upd1 : ContinuousAt (fun t : ℝ => Function.update p 1 t) (p 1) :=
      continuousAt_pi.mpr fun i => by
        by_cases h : i = 1
        · subst h; simp only [Function.update_self]; exact continuousAt_id
        · simp only [Function.update_of_ne h]; exact continuousAt_const
    have h0 : HasDerivAt (fun t : ℝ => (α (Conformal.plane (Function.update p 0 t))).im) 0 (p 0) :=
      (hasDerivAt_const (p 0) (0 : ℝ)).congr_of_eventuallyEq
        (hc_upd0.eventually (show ∀ᶠ y in 𝓝 (Function.update p 0 (p 0)),
          (α (Conformal.plane y)).im = 0 by rw [Function.update_eq_self]; exact him_ev))
    have h1 : HasDerivAt (fun t : ℝ => (α (Conformal.plane (Function.update p 1 t))).im) 0 (p 1) :=
      (hasDerivAt_const (p 1) (0 : ℝ)).congr_of_eventuallyEq
        (hc_upd1.eventually (show ∀ᶠ y in 𝓝 (Function.update p 1 (p 1)),
          (α (Conformal.plane y)).im = 0 by rw [Function.update_eq_self]; exact him_ev))
    have hda := hα_ana.differentiableAt.hasDerivAt
    have hd0 : (deriv α (Conformal.plane p)).im = 0 := by
      have hp0 : HasDerivAt (fun t : ℝ => Conformal.plane (Function.update p 0 t)) (1 : ℂ) (p 0) := by
        have : (fun t : ℝ => Conformal.plane (Function.update p 0 t)) =
            fun t : ℝ => (t : ℂ) + (p 1 : ℂ) * Complex.I := by funext t; rw [conformal_plane_eq]; simp
        rw [this]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := p 0)).add_const ((p 1 : ℂ) * Complex.I)
      have hc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p 0)
        (hda.scomp (p 0) (by simpa [Function.update_eq_self] using hp0))
      simpa using hc.unique h0
    have hd1 : (deriv α (Conformal.plane p)).re = 0 := by
      have hp1 : HasDerivAt (fun t : ℝ => Conformal.plane (Function.update p 1 t))
          Complex.I (p 1) := by
        have : (fun t : ℝ => Conformal.plane (Function.update p 1 t)) =
            fun t : ℝ => (p 0 : ℂ) + (t : ℂ) * Complex.I := by funext t; rw [conformal_plane_eq]; simp
        rw [this]
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := p 1)).mul_const Complex.I).const_add (p 0 : ℂ)
      have hc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p 1)
        (hda.scomp (p 1) (by simpa [Function.update_eq_self] using hp1))
      simpa [smul_eq_mul,Complex.mul_im] using hc.unique h1
    have hd_zero : deriv α (Conformal.plane p) = 0 := Complex.ext hd1 hd0
    have hα_d : deriv α (Conformal.plane p) =
        α (Conformal.plane p) * deriv S (Conformal.plane p) := by
      have := ((hS_ana.differentiableAt.hasDerivAt.cexp).const_mul (wc * (d : ℂ))).deriv
      simpa [α,mul_assoc] using this
    rw [hα_d] at hd_zero
    exact (mul_eq_zero.mp hd_zero).resolve_right hS_deriv
  have hwc : wc = 0 := by
    have h1 := (mul_eq_zero.mp hα_zero).resolve_right (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp h1).resolve_right (Complex.ofReal_ne_zero.mpr hB.scale.ne')
  have hw0 : w 0 = 0 := congrArg Complex.re hwc
  have hw1 : w 1 = 0 := congrArg Complex.im hwc
  have hw2 : w 2 ^ 2 = 1 := by
    have := hw_unit; simp [dotProduct,Fin.sum_univ_three,hw0,hw1] at this; nlinarith
  rcases sq_eq_one_iff.mp hw2 with h2 | h2
  · left; funext i; fin_cases i <;> simp [Motion.north,hw0,hw1,h2]
  · right; funext i; fin_cases i <;> simp [Motion.north,hw0,hw1,h2]

/-- Uniqueness of the unit translation vector `± north` for the fourth
translation family (`Helix.scaled`, `Helix.level`). -/
private lemma helix_unique_dir {U : Set Point} {k : ℝ} {θ : Scalar} {w : Point}
    (hk : k ≠ 0) (hθ : Polar.Branch U θ) (hne : U.Nonempty)
    (hw_unit : w ⬝ᵥ w = 1)
    (hw_bas : basicOnArcs (Helix.scaled k θ) (Helix.level k) U (D w (Helix.level k))) :
    w = Motion.north ∨ w = -Motion.north := by
  have hex_nz : ∃ p₀ ∈ U, θ p₀ ≠ 0 := by
    obtain ⟨p,hp⟩ := hne
    by_cases hp0 : θ p ≠ 0
    · exact ⟨p,hp,hp0⟩
    push Not at hp0
    let q : ℝ → Point := fun ε => ![p 0 - ε * p 1, p 1 + ε * p 0, p 2]
    have hqc : Continuous q := by
      apply continuous_pi; intro i; fin_cases i <;> fun_prop
    have hq0 : q 0 = p := by funext i; fin_cases i <;> simp [q]
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (hqc.isOpen_preimage U hθ.dom) 0
      (by simpa [hq0] using hp)
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hqU : q ε ∈ U := hball
      (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε_pos]; dsimp only [ε]; linarith)
    have hθ_ne : θ (q ε) ≠ 0 := by
      intro hz
      have hsy := hθ.y (q ε) hqU
      have hcx := hθ.x p hp
      have hsy0 := hθ.y p hp
      rw [hz,sin_zero,mul_zero] at hsy
      rw [hp0,sin_zero,mul_zero] at hsy0
      rw [hp0,cos_zero,mul_one] at hcx
      have hrp : 0 < Heat.Weighted.r p := hθ.away p hp
      have hq1 : p 1 + ε * p 0 = 0 := by simpa [q] using hsy.symm
      have hp1 : p 1 = 0 := hsy0.symm
      have hp0' : p 0 = Heat.Weighted.r p := hcx.symm
      rw [hp1,zero_add,hp0'] at hq1
      exact (mul_ne_zero hε_pos.ne' hrp.ne') hq1
    exact ⟨q ε,hqU,hθ_ne⟩
  obtain ⟨p₀,hp₀,hθ₀⟩ := hex_nz
  let b₀ : ℝ := Helix.level k p₀
  let a₀ : ℝ := Helix.scaled k θ p₀
  let t₀ : ℝ := p₀ 2
  have hr₀ : 0 < Heat.Weighted.r p₀ := hθ.away p₀ hp₀
  have ha₀ : a₀ ≠ 0 := mul_ne_zero hθ₀ (Real.exp_ne_zero _)
  let γ : ℝ → Point := fun t =>
    ![exp (b₀ - k * t) * cos (a₀ * exp (k * t)),
      exp (b₀ - k * t) * sin (a₀ * exp (k * t)), t]
  have hγ_t₀ : γ t₀ = p₀ := by
    have hb_eq : b₀ - k * t₀ = log (Heat.Weighted.r p₀) := by
      simp [b₀,Helix.level,Helix.axial,Heat.Weighted.Z,t₀]
    have ha_eq : a₀ * exp (k * t₀) = θ p₀ := by
      simp only [a₀,Helix.scaled,Helix.weight,Heat.Weighted.Z,t₀]
      rw [mul_assoc,← Real.exp_add]; simp
    funext i; fin_cases i
    · change exp (b₀ - k * t₀) * cos (a₀ * exp (k * t₀)) = p₀ 0
      rw [hb_eq,ha_eq,Real.exp_log hr₀,hθ.x p₀ hp₀]
    · change exp (b₀ - k * t₀) * sin (a₀ * exp (k * t₀)) = p₀ 1
      rw [hb_eq,ha_eq,Real.exp_log hr₀,hθ.y p₀ hp₀]
    · rfl
  have hγ_cont : Continuous γ := by
    apply continuous_pi; intro i; fin_cases i <;> fun_prop
  obtain ⟨ε,hε,hγ_sub⟩ := Metric.isOpen_iff.mp (hγ_cont.isOpen_preimage U hθ.dom) t₀
    (by simpa [hγ_t₀] using hp₀)
  have hγ_r (t : ℝ) : Heat.Weighted.r (γ t) = exp (b₀ - k * t) := by
    unfold Heat.Weighted.r
    change √((exp (b₀ - k * t) * cos (a₀ * exp (k * t))) ^ 2 +
      (exp (b₀ - k * t) * sin (a₀ * exp (k * t))) ^ 2) = exp (b₀ - k * t)
    have hsq : (exp (b₀ - k * t) * cos (a₀ * exp (k * t))) ^ 2 +
        (exp (b₀ - k * t) * sin (a₀ * exp (k * t))) ^ 2 = exp (b₀ - k * t) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (a₀ * exp (k * t))]
    rw [hsq,Real.sqrt_sq (Real.exp_pos _).le]
  have hγ_in (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) : γ t ∈ U :=
    hγ_sub (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2])
  have hγ_θ (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) : θ (γ t) = a₀ * exp (k * t) := by
    let φ : ℝ → ℝ := fun s => θ (γ s) - a₀ * exp (k * s)
    have hφ_c : ContinuousOn φ (Ioo (t₀ - ε) (t₀ + ε)) := fun s hs =>
      (((hθ.ana (γ s) (hγ_in s hs)).continuousAt.comp hγ_cont.continuousAt).sub
        (by fun_prop)).continuousWithinAt
    have hφ_cos (s : ℝ) (hs : s ∈ Ioo (t₀ - ε) (t₀ + ε)) : cos (θ (γ s)) = cos (a₀ * exp (k * s)) := by
      have hx := hθ.x (γ s) (hγ_in s hs); rw [hγ_r s] at hx
      exact mul_left_cancel₀ (Real.exp_pos _).ne' hx
    have hφ_sin (s : ℝ) (hs : s ∈ Ioo (t₀ - ε) (t₀ + ε)) : sin (θ (γ s)) = sin (a₀ * exp (k * s)) := by
      have hy := hθ.y (γ s) (hγ_in s hs); rw [hγ_r s] at hy
      exact mul_left_cancel₀ (Real.exp_pos _).ne' hy
    have hφ_0 : φ t₀ = 0 := by
      simp only [φ,hγ_t₀,a₀,Helix.scaled,Helix.weight,Heat.Weighted.Z,t₀]
      rw [mul_assoc,← Real.exp_add]; simp
    have hφ_int (s : ℝ) (hs : s ∈ Ioo (t₀ - ε) (t₀ + ε)) : ∃ m : ℤ, φ s = m * (2 * Real.pi) := by
      have hexp : Complex.exp ((φ s : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_mul_I]
        apply Complex.ext
        · have hc1 : cos (φ s) = 1 := by
            simp only [φ,Real.cos_sub,hφ_cos s hs,hφ_sin s hs]
            nlinarith [Real.sin_sq_add_cos_sq (a₀ * exp (k * s))]
          simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
            ← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re,Complex.ofReal_im,
            mul_zero,mul_one,sub_zero,add_zero,Complex.one_re,hc1]
        · have hs1 : sin (φ s) = 0 := by
            simp only [φ,Real.sin_sub,hφ_cos s hs,hφ_sin s hs]; ring
          simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
            ← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re,Complex.ofReal_im,
            mul_zero,mul_one,add_zero,Complex.one_im,hs1]
      obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hexp
      refine ⟨m,?_⟩
      have h1 : (φ s : ℂ) = (m : ℂ) * (2 * Real.pi) :=
        mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using hm)
      exact_mod_cast h1
    let A := {s ∈ Ioo (t₀ - ε) (t₀ + ε) | φ s = 0}
    let B := {s ∈ Ioo (t₀ - ε) (t₀ + ε) | φ s ≠ 0}
    have hAo : IsOpen A := isOpen_iff_mem_nhds.mpr fun s hs => by
      have hc_s := hφ_c.continuousAt (isOpen_Ioo.mem_nhds hs.1)
      filter_upwards [isOpen_Ioo.mem_nhds hs.1,
        hc_s.eventually (Metric.ball_mem_nhds (φ s) Real.pi_pos)] with u hu hball
      refine ⟨hu,?_⟩
      obtain ⟨m,hm⟩ := hφ_int u hu
      have hlt : |φ u| < Real.pi := by
        have : |φ u - φ s| < Real.pi := by simpa [Metric.mem_ball,Real.dist_eq] using hball
        rwa [hs.2,sub_zero] at this
      rw [hm,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlt
      have hm0 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have : m = 0 := by
        have h1 : |m| < 1 := by exact_mod_cast hm0
        rw [abs_lt] at h1; omega
      rw [hm,this]; simp
    have hBo : IsOpen B := isOpen_iff_mem_nhds.mpr fun s hs => by
      have hc_s := hφ_c.continuousAt (isOpen_Ioo.mem_nhds hs.1)
      filter_upwards [isOpen_Ioo.mem_nhds hs.1,hc_s.eventually_ne hs.2] with u hu hne
      exact ⟨hu,hne⟩
    have hcov := isPreconnected_Ioo.subset_left_of_subset_union hAo hBo
      (disjoint_iff_inter_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun u ⟨h1,h2⟩ => h2.2 h1.2))
      (fun u hu => (em (φ u = 0)).elim (fun h1 => Or.inl ⟨hu,h1⟩) (fun h2 => Or.inr ⟨hu,h2⟩))
      ⟨t₀,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,hφ_0⟩
    exact sub_eq_zero.mp (hcov ht).2
  have hγ_arc (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) :
      γ t ∈ arc (Helix.scaled k θ) (Helix.level k) U p₀ := by
    have hc : IsPreconnected (γ '' Ioo (t₀ - ε) (t₀ + ε)) :=
      isPreconnected_Ioo.image γ hγ_cont.continuousOn
    have hsub : γ '' Ioo (t₀ - ε) (t₀ + ε) ⊆ Heat.Flows.fibre (Helix.scaled k θ) (Helix.level k) U p₀ := by
      rintro _ ⟨s,hs,rfl⟩
      refine ⟨hγ_in s hs,?_,?_⟩
      · simp only [Helix.scaled,Helix.weight,Heat.Weighted.Z,hγ_θ s hs]
        change a₀ * exp (k * s) * exp (-k * s) = a₀
        rw [mul_assoc,← Real.exp_add]; simp
      · simp only [Helix.level,Helix.axial,Heat.Weighted.Z,hγ_r s]
        rw [Real.log_exp]; dsimp only [b₀,Helix.level,Helix.axial,Heat.Weighted.Z,γ,Matrix.cons_val]; ring
    exact hc.subset_connectedComponentIn ⟨t₀,⟨by linarith,by linarith⟩,hγ_t₀⟩ hsub ⟨t,ht,rfl⟩
  have hlev_ana (x : Point) (hx : x ∈ U) : AnalyticAt ℝ (Helix.level k) x := by
    have hrt := hθ.away x hx
    have hra : AnalyticAt ℝ Heat.Weighted.r x :=
      anaSqrt (ana_r2 x) (by
        have hsq : Heat.Weighted.r x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          unfold Heat.Weighted.r; rw [Real.sq_sqrt (by positivity)]
        linarith [sq_pos_of_pos hrt])
    exact anaAdd (ana_log_comp hra hrt) (anaMul analyticAt_const (ana_proj 2 x))
  have hD_const (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) :
      D w (Helix.level k) (γ t) = D w (Helix.level k) p₀ :=
    hw_bas p₀ hp₀ (γ t) (hγ_arc t ht) p₀ (mem_arc _ _ hp₀)
  have hD_eval (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) :
      D w (Helix.level k) (γ t) =
        exp (k * t - b₀) * (w 0 * cos (a₀ * exp (k * t)) + w 1 * sin (a₀ * exp (k * t))) + k * w 2 := by
    have hgt := hγ_in t ht
    have hrt : 0 < Heat.Weighted.r (γ t) := hθ.away (γ t) hgt
    rw [D_grad w (hlev_ana (γ t) hgt)]
    have hgrad : gradient (Helix.level k) (γ t) =
        (Heat.Weighted.r (γ t))⁻¹ • gradient Heat.Weighted.r (γ t) + k • gradient Heat.Weighted.Z (γ t) := by
      change gradient (fun y => (log ∘ Heat.Weighted.r) y + k * Heat.Weighted.Z y) (γ t) = _
      have hra : AnalyticAt ℝ Heat.Weighted.r (γ t) :=
        anaSqrt (ana_r2 (γ t)) (by
          have : Heat.Weighted.r (γ t) ^ 2 = (γ t) 0 ^ 2 + (γ t) 1 ^ 2 := by
            unfold Heat.Weighted.r; rw [Real.sq_sqrt (by positivity)]
          linarith [sq_pos_of_pos hrt])
      have ha1 : AnalyticAt ℝ (log ∘ Heat.Weighted.r) (γ t) := ana_log_comp hra hrt
      have ha2 : AnalyticAt ℝ (fun y => k * Heat.Weighted.Z y) (γ t) :=
        anaMul analyticAt_const (ana_proj 2 (γ t))
      rw [grad_add' ha1 ha2,Helix.log_grad hrt,
        show gradient (fun y => k * Heat.Weighted.Z y) (γ t) = k • gradient Heat.Weighted.Z (γ t) from
          grad_smul' k (ana_proj 2 (γ t))]
    rw [hgrad,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      Polar.grad_radius hrt,Heat.Weighted.z_grad,hγ_r t]
    simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,zero_mul,add_zero,zero_add,γ,Real.exp_sub]
    field_simp [(Real.exp_pos (b₀ - k * t)).ne']
  let u₀ : ℝ := exp (k * t₀)
  have hu₀ : 0 < u₀ := Real.exp_pos _
  let C : ℝ := exp b₀ * (D w (Helix.level k) p₀ - k * w 2)
  let g : ℝ → ℝ := fun u => w 0 * cos (a₀ * u) + w 1 * sin (a₀ * u)
  have hgu_ev : ∀ᶠ u in 𝓝 u₀, g u = C / u := by
    have hlog_c : ContinuousAt (fun u : ℝ => log u / k) u₀ :=
      (continuousAt_log hu₀.ne').div_const k
    have hlog_0 : log u₀ / k = t₀ := by simp [u₀,Real.log_exp]; field_simp [hk]
    filter_upwards [lt_mem_nhds hu₀,
      hlog_c.eventually (show ∀ᶠ y in 𝓝 (log u₀ / k), y ∈ Ioo (t₀ - ε) (t₀ + ε) by
        rw [hlog_0]; exact isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩)] with u hu htu
    have heu : exp (k * (log u / k)) = u := by
      rw [show k * (log u / k) = log u by field_simp [hk],Real.exp_log hu]
    have h1 := hD_eval (log u / k) htu
    rw [hD_const (log u / k) htu,heu,Real.exp_sub] at h1
    have hu' : u ≠ 0 := hu.ne'
    have heq : (u / exp b₀) * g u = D w (Helix.level k) p₀ - k * w 2 := by
      dsimp only [g]; rw [heu] at h1; linarith
    have : u * g u = C := by
      have := congrArg (exp b₀ * ·) heq
      field_simp [(Real.exp_pos b₀).ne'] at this
      dsimp only [C]; linarith
    exact (eq_div_iff hu').mpr (by linarith)
  have hg1 (u : ℝ) : HasDerivAt g (a₀ * (-w 0 * sin (a₀ * u) + w 1 * cos (a₀ * u))) u := by
    have hc : HasDerivAt (fun s => w 0 * cos (a₀ * s)) (w 0 * (-sin (a₀ * u) * a₀)) u := by
      simpa [mul_comm,mul_assoc] using (((hasDerivAt_id u).const_mul a₀).cos).const_mul (w 0)
    have hs : HasDerivAt (fun s => w 1 * sin (a₀ * s)) (w 1 * (cos (a₀ * u) * a₀)) u := by
      simpa [mul_comm,mul_assoc] using (((hasDerivAt_id u).const_mul a₀).sin).const_mul (w 1)
    exact (hc.add hs).congr_deriv (by ring)
  have hg2 (u : ℝ) : HasDerivAt (fun s => a₀ * (-w 0 * sin (a₀ * s) + w 1 * cos (a₀ * s)))
      (-(a₀ ^ 2) * g u) u := by
    have hs : HasDerivAt (fun s => -w 0 * sin (a₀ * s)) (-w 0 * (cos (a₀ * u) * a₀)) u := by
      simpa [mul_comm,mul_assoc] using (((hasDerivAt_id u).const_mul a₀).sin).const_mul (-w 0)
    have hc : HasDerivAt (fun s => w 1 * cos (a₀ * s)) (w 1 * (-sin (a₀ * u) * a₀)) u := by
      simpa [mul_comm,mul_assoc] using (((hasDerivAt_id u).const_mul a₀).cos).const_mul (w 1)
    exact ((hs.add hc).const_mul a₀).congr_deriv (by dsimp only [g]; ring)
  have hdg_ev : ∀ᶠ u in 𝓝 u₀,
      a₀ * (-w 0 * sin (a₀ * u) + w 1 * cos (a₀ * u)) = -C / u ^ 2 := by
    filter_upwards [lt_mem_nhds hu₀,eventually_eventually_nhds.mpr hgu_ev] with u hu heq
    have hdiv : HasDerivAt (fun s => C / s) (-C / u ^ 2) u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hu.ne').const_mul C
    exact (hg1 u).unique (hdiv.congr_of_eventuallyEq heq)
  have hddg : -(a₀ ^ 2) * (C / u₀) = 2 * C / u₀ ^ 3 := by
    have hdiv2 : HasDerivAt (fun s => -C / s ^ 2) (2 * C / u₀ ^ 3) u₀ := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u₀) u₀ := by simpa using hasDerivAt_pow 2 u₀
      exact ((hasDerivAt_const u₀ (-C)).div hp (pow_ne_zero 2 hu₀.ne')).congr_deriv
        (by field_simp [hu₀.ne']; ring)
    have heq := (hg2 u₀).unique (hdiv2.congr_of_eventuallyEq hdg_ev)
    rwa [hgu_ev.self_of_nhds] at heq
  have hC0 : C = 0 := by
    have hm : C * (a₀ ^ 2 * u₀ ^ 2 + 2) = 0 := by field_simp [hu₀.ne'] at hddg; linarith
    exact (mul_eq_zero.mp hm).resolve_right (by positivity)
  have hg0 : w 0 * cos (a₀ * u₀) + w 1 * sin (a₀ * u₀) = 0 := by
    have := hgu_ev.self_of_nhds; rw [hC0,zero_div] at this; exact this
  have hdg0 : -w 0 * sin (a₀ * u₀) + w 1 * cos (a₀ * u₀) = 0 := by
    have := hdg_ev.self_of_nhds; rw [hC0,neg_zero,zero_div] at this
    exact (mul_eq_zero.mp this).resolve_left ha₀
  have hsq : w 0 ^ 2 + w 1 ^ 2 = 0 := by
    have h1 := Real.sin_sq_add_cos_sq (a₀ * u₀)
    nlinarith [sq_nonneg (w 0 * cos (a₀ * u₀) + w 1 * sin (a₀ * u₀)),
      sq_nonneg (-w 0 * sin (a₀ * u₀) + w 1 * cos (a₀ * u₀))]
  have hw0 : w 0 = 0 := by nlinarith
  have hw1 : w 1 = 0 := by nlinarith
  have hw2 : w 2 ^ 2 = 1 := by
    have := hw_unit; simp [dotProduct,Fin.sum_univ_three,hw0,hw1] at this; nlinarith
  rcases sq_eq_one_iff.mp hw2 with h2 | h2
  · left; funext i; fin_cases i <;> simp [Motion.north,hw0,hw1,h2]
  · right; funext i; fin_cases i <;> simp [Motion.north,hw0,hw1,h2]

/-- Global unique translation direction (`thm:rank1-global` Case B):
on any connected Regime I rank-one system on `B` that is NOT everywhere
transnormal, there exists a unit vector `v : Point`, UNIQUE up to sign
`± v` among all unit vectors preserving snapshot arc-basicity
(`TranslatesSystem B I a b u w`), such that `D v` preserves all analytic
arc-basic functions on `B` (in particular every snapshot `u t`). -/
theorem parabolic_global_translation_dir {B : Set Point} {I : Set ℝ} {a b : Scalar}
    {u : ℝ → Scalar}
    (hsys : Snapshot.System B I a b u) (hi : IsPreconnected I)
    (hB : B.Nonempty)
    (hD : ∃ Dset : Set Point, IsOpen Dset ∧ Dset ⊆ B ∧ B ⊆ closure Dset ∧
      ∀ p ∈ Dset, ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels),
        0 < δ ∧ ball p δ ⊆ Dset ∧
        LineChart (ball p δ) r s A' vertical W' V' ∧
        (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
        Snapshot.System (ball p δ) I r s u ∧
        (∀ y ∈ ball p δ, ¬ Depends r (speed r) y) ∧
        TranslationODE.Models (ball p δ) r s) :
    ∃ v : Point, Translates B a b v ∧
      TranslatesSystem B I a b u v ∧
      ∀ w : Point, TranslatesSystem B I a b u w → w = v ∨ w = -v := by
  obtain ⟨Dset,_,hDB,hdense,hloc⟩ := hD
  obtain ⟨p₀,hp₀⟩ := hB
  obtain ⟨p,_,hpD⟩ := _root_.mem_closure_iff.mp (hdense hp₀) B hsys.dom hp₀
  obtain ⟨δ,r,s,A',W',V',hδ,hsubD,hline,horth,hsys_loc,hnot_dep,hmod⟩ := hloc p hpD
  have hsubB : ball p δ ⊆ B := hsubD.trans hDB
  have hsys_ab_loc : Snapshot.System (ball p δ) I a b u :=
    ⟨⟨open_ball p δ,fun z hz => hsys.left z (hsubB hz),
      fun z hz => hsys.right z (hsubB hz),
      fun z hz => hsys.reg z (hsubB hz)⟩,
      preconnected_ball p δ,hsys.time,
      ⟨fun t ht z hz => hsys.heat.heat t ht z (hsubB hz),
       fun t ht z hz => hsys.heat.field t ht z (hsubB hz),
       fun t ht z hz => hsys.heat.grad t ht z (hsubB hz),
       fun t ht z hz => hsys.heat.lap t ht z (hsubB hz)⟩,
      fun t ht x hx y hy z hz =>
        hsys.basic t ht x (hsubB hx) y (Snapshot.arc_subset hsubB hx hy)
          z (Snapshot.arc_subset hsubB hx hz),
      fun z hz => hsys.spans z (hsubB hz)⟩
  have harc_eq : ∀ z ∈ ball p δ, arc a b (ball p δ) z = arc r s (ball p δ) z := fun z hz => by
    obtain ⟨t₁,ht₁,t₂,ht₂,hr⟩ := Snapshot.spanning_pair (hsys_loc.spans z hz)
    exact (hsys_ab_loc.change ht₁ ht₂ hz hr).1.trans (hsys_loc.change ht₁ ht₂ hz hr).1.symm
  have hbas_iff (f : Scalar) : basicOnArcs a b (ball p δ) f ↔ basicOnArcs r s (ball p δ) f :=
    ⟨fun hb z hz x hx y hy =>
       hb z hz x (show x ∈ arc a b (ball p δ) z by rw [harc_eq z hz]; exact hx)
                y (show y ∈ arc a b (ball p δ) z by rw [harc_eq z hz]; exact hy),
     fun hb z hz x hx y hy =>
       hb z hz x (show x ∈ arc r s (ball p δ) z by rw [← harc_eq z hz]; exact hx)
                y (show y ∈ arc r s (ball p δ) z by rw [← harc_eq z hz]; exact hy)⟩
  have huniq_dir : ∀ w : Point, TranslatesSystem B I a b u w →
      ∃ R : Motion, (R.Oᵀ *ᵥ w = Motion.north ∨ R.Oᵀ *ᵥ w = -Motion.north) ∧
        ∀ w' : Point, TranslatesSystem B I a b u w' →
          R.Oᵀ *ᵥ w' = Motion.north ∨ R.Oᵀ *ᵥ w' = -Motion.north := by
    intro w _
    rcases hmod with ⟨R,k,d,D',F,ζ,hF,hsm⟩ | ⟨R,k,θ,hk,hθ,hsm⟩
    · have hpull_sys : Snapshot.System (R.act ⁻¹' ball p δ) I (a ∘ R.act) (b ∘ R.act)
          (fun t => u t ∘ R.act) := R.system hsys_ab_loc
      have hreg_cf (x : Point) (hx : x ∈ R.act ⁻¹' ball p δ) :
          regular (Conformal.level ζ) (Conformal.label D' k ζ) x := by
        have hB' := hF.branch
        have hSx : AnalyticAt ℂ (Conformal.symbol D' k ∘ ζ) (Conformal.plane x) :=
          (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp).comp (hB'.analytic x hx)
        have hS0 : deriv (Conformal.symbol D' k ∘ ζ) (Conformal.plane x) ≠ 0 := by
          have h1 := (Conformal.symbol_deriv D' k (ζ (Conformal.plane x))).comp
            (Conformal.plane x) (hB'.analytic x hx).differentiableAt.hasDerivAt
          rw [h1.deriv]
          refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hB'.frequency)
            (Conformal.symbol_nonzero hB'.amplitude k _)) ?_
          rw [hB'.slope x hx]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hB'.scale.ne') (Complex.exp_ne_zero _)
        have hSd := plane_deriv_cf _ x hSx
        have hζd := plane_deriv_cf ζ x (hB'.analytic x hx)
        have hRe : AnalyticAt ℝ (Conformal.realOf ζ) x := ana_realOf (hB'.analytic x hx)
        have hga2 : coordinate 2 (Conformal.level ζ) x = 1 := by
          have hid : HasDerivAt (fun t : ℝ => t) 1 (x 2) := hasDerivAt_id (x 2)
          have hd := (hid.fun_add (partial_at' hRe.differentiableAt 2)).deriv
          change deriv (fun t => t + Conformal.realOf ζ (Function.update x 2 t)) (x 2) = _
          have hz2 : coordinate 2 (Conformal.realOf ζ) x = 0 := hζd.2.2
          rw [hd,hz2,add_zero]
        intro hz
        have hga2' : gradient (Conformal.level ζ) x 2 = 1 := hga2
        have hgb0 : gradient (Conformal.label D' k ζ) x 0 = (deriv (Conformal.symbol D' k ∘ ζ) (Conformal.plane x)).re := hSd.1
        have hgb1 : gradient (Conformal.label D' k ζ) x 1 = -(deriv (Conformal.symbol D' k ∘ ζ) (Conformal.plane x)).im := hSd.2.1
        have hgb2 : gradient (Conformal.label D' k ζ) x 2 = 0 := hSd.2.2
        have hc0 : gradient (Conformal.level ζ) x 1 * gradient (Conformal.label D' k ζ) x 2 -
            gradient (Conformal.level ζ) x 2 * gradient (Conformal.label D' k ζ) x 1 = 0 := by
          simpa [crossProduct] using congrFun hz 0
        have hc1 : gradient (Conformal.level ζ) x 2 * gradient (Conformal.label D' k ζ) x 0 -
            gradient (Conformal.level ζ) x 0 * gradient (Conformal.label D' k ζ) x 2 = 0 := by
          simpa [crossProduct] using congrFun hz 1
        rw [hga2',hgb1,hgb2] at hc0
        rw [hga2',hgb0,hgb2] at hc1
        exact hS0 (Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith))
      have ha_cf : AnalyticOnNhd ℝ (Conformal.level ζ) (R.act ⁻¹' ball p δ) := fun x hx =>
        anaAdd (ana_proj 2 x) (ana_realOf (hF.branch.analytic x hx))
      have hb_cf : AnalyticOnNhd ℝ (Conformal.label D' k ζ) (R.act ⁻¹' ball p δ) := fun x hx =>
        ana_realOf ((analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp).comp
          (hF.branch.analytic x hx))
      have hsame_arc (q : Point) (hq : q ∈ R.act ⁻¹' ball p δ) :
          arc (Conformal.level ζ) (Conformal.label D' k ζ) (R.act ⁻¹' ball p δ) q =
          arc (a ∘ R.act) (b ∘ R.act) (R.act ⁻¹' ball p δ) q := by
        have hfib_eq : Heat.Flows.fibre (Conformal.level ζ) (Conformal.label D' k ζ) (R.act ⁻¹' ball p δ) q =
            Heat.Flows.fibre (r ∘ R.act) (s ∘ R.act) (R.act ⁻¹' ball p δ) q := by
          ext z; constructor
          · rintro ⟨hz,h1,h2⟩
            have := pair_eq_iff.mp ((hsm.pair hz hq).mpr (pair_eq_iff.mpr ⟨h1,h2⟩))
            exact ⟨hz,this.1,this.2⟩
          · rintro ⟨hz,h1,h2⟩
            have := pair_eq_iff.mp ((hsm.pair hz hq).mp (pair_eq_iff.mpr ⟨h1,h2⟩))
            exact ⟨hz,this.1,this.2⟩
        have h1 : arc (Conformal.level ζ) (Conformal.label D' k ζ) (R.act ⁻¹' ball p δ) q =
            arc (r ∘ R.act) (s ∘ R.act) (R.act ⁻¹' ball p δ) q := by
          change connectedComponentIn _ q = connectedComponentIn _ q; rw [hfib_eq]
        obtain ⟨t₁,ht₁,t₂,ht₂,hrq⟩ := Snapshot.spanning_pair (hpull_sys.spans q hq)
        have hc1 := hpull_sys.change ht₁ ht₂ hq hrq
        have hc2 := (R.system hsys_loc).change ht₁ ht₂ hq hrq
        exact h1.trans (hc2.1.trans hc1.1.symm)
      have hcheck (u_v : Point) (hu_v : TranslatesSystem B I a b u u_v) :
          R.Oᵀ *ᵥ u_v = Motion.north ∨ R.Oᵀ *ᵥ u_v = -Motion.north := by
        have hunit : (R.Oᵀ *ᵥ u_v) ⬝ᵥ (R.Oᵀ *ᵥ u_v) = 1 := by
          rw [dotProduct_mulVec,vecMul_transpose,Matrix.mulVec_mulVec,R.orth,Matrix.one_mulVec,hu_v.1]
        have hts : TranslatesSystem (R.act ⁻¹' ball p δ) I (a ∘ R.act) (b ∘ R.act)
            (fun t => u t ∘ R.act) (R.Oᵀ *ᵥ u_v) := by
          refine ⟨hunit,fun t ht q hq x hx y hy => ?_⟩
          have hD_eq (z : Point) (hz : z ∈ R.act ⁻¹' ball p δ) :
              D (R.Oᵀ *ᵥ u_v) (u t ∘ R.act) z = D u_v (u t) (R.act z) := by
            have hta := hsys.analytic t ht (R.act z) (hsubB hz)
            rw [D_grad _ (hta.comp (R.analytic z)),R.grad_at hta.differentiableAt,R.scalar,D_grad _ hta]
          have hmaps (z : Point) (hz : z ∈ arc (a ∘ R.act) (b ∘ R.act) (R.act ⁻¹' ball p δ) q) :
              R.act z ∈ arc a b B (R.act q) := by
            have hc : IsPreconnected (R.act '' arc (a ∘ R.act) (b ∘ R.act) (R.act ⁻¹' ball p δ) q) :=
              isPreconnected_connectedComponentIn.image R.act R.cont.continuousOn
            refine hc.subset_connectedComponentIn ⟨q,mem_arc _ _ hq,rfl⟩ ?_ ⟨z,hz,rfl⟩
            rintro _ ⟨w',hw',rfl⟩
            exact ⟨hsubB (on_arc hw').1,(on_arc hw').2.1,(on_arc hw').2.2⟩
          rw [hD_eq x (on_arc hx).1,hD_eq y (on_arc hy).1]
          exact hu_v.2 t ht (R.act q) (hsubB hq) (R.act x) (hmaps x hx) (R.act y) (hmaps y hy)
        have hbas := (basic_of_system_pair hpull_sys ha_cf hb_cf hreg_cf hsame_arc hts).1
        exact conformal_unique_dir hF ⟨R.rev.act p,by rw [mem_preimage,R.act_rev]; exact mem_ball hδ⟩
          hunit hbas
      exact ⟨R,hcheck w ‹_›,hcheck⟩
    · have hpull_sys : Snapshot.System (R.act ⁻¹' ball p δ) I (a ∘ R.act) (b ∘ R.act)
          (fun t => u t ∘ R.act) := R.system hsys_ab_loc
      have hreg_hx (x : Point) (hx : x ∈ R.act ⁻¹' ball p δ) :
          regular (Helix.scaled k θ) (Helix.level k) x := by
        have hr := hθ.away x hx
        have hθx := hθ.ana x hx
        have h1 : gradient (Helix.scaled k θ) x =
            exp (-k * Heat.Weighted.Z x) • gradient θ x -
            (k * θ x * exp (-k * Heat.Weighted.Z x)) • gradient Heat.Weighted.Z x := by
          change gradient (fun y => θ y * exp (-k * y 2)) x = _
          have he := ana_exp_lin k x
          rw [grad_mul' hθx he]
          have hg_e : gradient (fun y : Point => exp (-k * y 2)) x =
              (-k * exp (-k * x 2)) • gradient Heat.Weighted.Z x := by
            funext i; fin_cases i
            · change coordinate 0 (fun y : Point => exp (-k * y 2)) x = _; simp [coordinate,Heat.Weighted.z_grad]
            · change coordinate 1 (fun y : Point => exp (-k * y 2)) x = _; simp [coordinate,Heat.Weighted.z_grad]
            · change coordinate 2 (fun y : Point => exp (-k * y 2)) x = _
              have hd : HasDerivAt (fun t : ℝ => exp (-k * t)) (-k * exp (-k * x 2)) (x 2) := by
                simpa [mul_comm] using ((hasDerivAt_id (x 2)).const_mul (-k)).exp
              simpa [coordinate,Heat.Weighted.z_grad] using hd.deriv
          rw [hg_e]; funext i; simp [Heat.Weighted.Z]; ring
        have hra : AnalyticAt ℝ Heat.Weighted.r x :=
          anaSqrt (ana_r2 x) (by
            have : Heat.Weighted.r x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
              unfold Heat.Weighted.r; rw [Real.sq_sqrt (by positivity)]
            linarith [sq_pos_of_pos hr])
        have h2 : gradient (Helix.level k) x =
            (Heat.Weighted.r x)⁻¹ • gradient Heat.Weighted.r x + k • gradient Heat.Weighted.Z x := by
          change gradient (fun y => (log ∘ Heat.Weighted.r) y + k * Heat.Weighted.Z y) x = _
          have ha1 : AnalyticAt ℝ (log ∘ Heat.Weighted.r) x := ana_log_comp hra hr
          have ha2 : AnalyticAt ℝ (fun y => k * Heat.Weighted.Z y) x :=
            anaMul analyticAt_const (ana_proj 2 x)
          rw [grad_add' ha1 ha2,Helix.log_grad hr,
            show gradient (fun y => k * Heat.Weighted.Z y) x = k • gradient Heat.Weighted.Z x from
              grad_smul' k (ana_proj 2 x)]
        have hθ_grad : gradient θ x =
            ![-x 1 / (Heat.Weighted.r x) ^ 2, x 0 / (Heat.Weighted.r x) ^ 2, 0] := by
          have hcos := hθ.x; have hsin := hθ.y
          have hpd (i : Fin 3) :
              coordinate i Heat.Weighted.r x * cos (θ x) -
              Heat.Weighted.r x * sin (θ x) * coordinate i θ x = (if i = 0 then 1 else 0) ∧
              coordinate i Heat.Weighted.r x * sin (θ x) +
              Heat.Weighted.r x * cos (θ x) * coordinate i θ x = (if i = 1 then 1 else 0) := by
            have he1 : (fun y => Heat.Weighted.r y * cos (θ y)) =ᶠ[𝓝 x] fun y => y 0 :=
              Filter.Eventually.mono (hθ.dom.mem_nhds hx) fun y hy => hcos y hy
            have he2 : (fun y => Heat.Weighted.r y * sin (θ y)) =ᶠ[𝓝 x] fun y => y 1 :=
              Filter.Eventually.mono (hθ.dom.mem_nhds hx) fun y hy => hsin y hy
            have hd1 := congrFun (grad_congr he1) i
            have hd2 := congrFun (grad_congr he2) i
            have hθd : HasDerivAt (fun t => θ (Function.update x i t)) (coordinate i θ x) (x i) :=
              partial_at' hθx.differentiableAt i
            have hc1 : HasDerivAt (fun t => cos (θ (Function.update x i t)))
                (-sin (θ x) * coordinate i θ x) (x i) := by
              have := (Real.hasDerivAt_cos (θ (Function.update x i (x i)))).comp (x i) hθd
              simpa [Function.comp_def,Function.update_eq_self] using this
            have hs1 : HasDerivAt (fun t => sin (θ (Function.update x i t)))
                (cos (θ x) * coordinate i θ x) (x i) := by
              have := (Real.hasDerivAt_sin (θ (Function.update x i (x i)))).comp (x i) hθd
              simpa [Function.comp_def,Function.update_eq_self] using this
            have hrd : HasDerivAt (fun t => Heat.Weighted.r (Function.update x i t))
                (coordinate i Heat.Weighted.r x) (x i) :=
              partial_at' hra.differentiableAt i
            have hm1 := (hrd.fun_mul hc1).deriv
            have hm2 := (hrd.fun_mul hs1).deriv
            constructor
            · have hd1' : coordinate i (fun y => Heat.Weighted.r y * cos (θ y)) x =
                  coordinate i (fun y : Point => y 0) x := hd1
              have hlhs : coordinate i (fun y => Heat.Weighted.r y * cos (θ y)) x =
                coordinate i Heat.Weighted.r x * cos (θ x) +
                Heat.Weighted.r x * (-sin (θ x) * coordinate i θ x) := by
                change deriv (fun t => Heat.Weighted.r (Function.update x i t) * cos (θ (Function.update x i t))) (x i) = _
                rw [hm1]; simp only [Function.update_eq_self]
              have hci : coordinate i (fun y : Point => y 0) x = if i = 0 then 1 else 0 := by
                fin_cases i <;> simp [coordinate]
              linarith
            · have hd2' : coordinate i (fun y => Heat.Weighted.r y * sin (θ y)) x =
                  coordinate i (fun y : Point => y 1) x := hd2
              have hlhs : coordinate i (fun y => Heat.Weighted.r y * sin (θ y)) x =
                coordinate i Heat.Weighted.r x * sin (θ x) +
                Heat.Weighted.r x * (cos (θ x) * coordinate i θ x) := by
                change deriv (fun t => Heat.Weighted.r (Function.update x i t) * sin (θ (Function.update x i t))) (x i) = _
                rw [hm2]; simp only [Function.update_eq_self]
              have hci : coordinate i (fun y : Point => y 1) x = if i = 1 then 1 else 0 := by
                fin_cases i <;> simp [coordinate]
              linarith
          funext i
          obtain ⟨h1i,h2i⟩ := hpd i
          have hsol : (Heat.Weighted.r x) ^ 2 * coordinate i θ x =
              x 0 * (if i = 1 then 1 else 0) - x 1 * (if i = 0 then 1 else 0) := by
            rw [← hcos x hx,← hsin x hx]
            have hsc : cos (θ x) ^ 2 + sin (θ x) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ x)
            have hcomb : (Heat.Weighted.r x * cos (θ x)) *
                (coordinate i Heat.Weighted.r x * sin (θ x) + Heat.Weighted.r x * cos (θ x) * coordinate i θ x) -
              (Heat.Weighted.r x * sin (θ x)) *
                (coordinate i Heat.Weighted.r x * cos (θ x) - Heat.Weighted.r x * sin (θ x) * coordinate i θ x) =
              Heat.Weighted.r x ^ 2 * (cos (θ x) ^ 2 + sin (θ x) ^ 2) * coordinate i θ x := by ring
            rw [hsc,mul_one] at hcomb
            rw [← hcomb,h1i,h2i]
          fin_cases i
          · change coordinate 0 θ x = -x 1 / (Heat.Weighted.r x) ^ 2
            simp at hsol; exact (eq_div_iff (pow_ne_zero 2 hr.ne')).mpr (by linarith)
          · change coordinate 1 θ x = x 0 / (Heat.Weighted.r x) ^ 2
            simp at hsol; exact (eq_div_iff (pow_ne_zero 2 hr.ne')).mpr (by linarith)
          · change coordinate 2 θ x = 0
            simpa [hr.ne'] using hsol
        intro hz
        have h2z := congrFun hz 2
        change (gradient (Helix.scaled k θ) x ⨯₃ gradient (Helix.level k) x) 2 = 0 at h2z
        have hsq : x 0 ^ 2 + x 1 ^ 2 = (Heat.Weighted.r x) ^ 2 := by
          unfold Heat.Weighted.r; exact (Real.sq_sqrt (by positivity)).symm
        have hg10 : gradient (Helix.scaled k θ) x 0 =
            exp (-k * Heat.Weighted.Z x) * (-x 1 / (Heat.Weighted.r x) ^ 2) := by
          simp [h1,hθ_grad,Heat.Weighted.z_grad]
        have hg11 : gradient (Helix.scaled k θ) x 1 =
            exp (-k * Heat.Weighted.Z x) * (x 0 / (Heat.Weighted.r x) ^ 2) := by
          simp [h1,hθ_grad,Heat.Weighted.z_grad]
        have hg20 : gradient (Helix.level k) x 0 =
            (Heat.Weighted.r x)⁻¹ * (x 0 / Heat.Weighted.r x) := by
          simp [h2,Polar.grad_radius hr,Heat.Weighted.z_grad]
        have hg21 : gradient (Helix.level k) x 1 =
            (Heat.Weighted.r x)⁻¹ * (x 1 / Heat.Weighted.r x) := by
          simp [h2,Polar.grad_radius hr,Heat.Weighted.z_grad]
        have h2z_exp : gradient (Helix.scaled k θ) x 0 * gradient (Helix.level k) x 1 -
            gradient (Helix.scaled k θ) x 1 * gradient (Helix.level k) x 0 = 0 := by
          simpa [crossProduct] using h2z
        rw [hg10,hg11,hg20,hg21] at h2z_exp
        have hval : exp (-k * Heat.Weighted.Z x) * (-x 1 / (Heat.Weighted.r x) ^ 2) *
            ((Heat.Weighted.r x)⁻¹ * (x 1 / Heat.Weighted.r x)) -
            exp (-k * Heat.Weighted.Z x) * (x 0 / (Heat.Weighted.r x) ^ 2) *
            ((Heat.Weighted.r x)⁻¹ * (x 0 / Heat.Weighted.r x)) =
            -(exp (-k * Heat.Weighted.Z x) / (Heat.Weighted.r x) ^ 2) := by
          field_simp [hr.ne']; nlinarith [hsq]
        rw [hval,neg_eq_zero] at h2z_exp
        exact (div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hr.ne')) h2z_exp
      have ha_hx : AnalyticOnNhd ℝ (Helix.scaled k θ) (R.act ⁻¹' ball p δ) := fun x hx =>
        anaMul (hθ.ana x hx) (ana_exp_lin k x)
      have hb_hx : AnalyticOnNhd ℝ (Helix.level k) (R.act ⁻¹' ball p δ) := fun x hx => by
        have hr := hθ.away x hx
        have hra : AnalyticAt ℝ Heat.Weighted.r x :=
          anaSqrt (ana_r2 x) (by
            have : Heat.Weighted.r x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
              unfold Heat.Weighted.r; rw [Real.sq_sqrt (by positivity)]
            linarith [sq_pos_of_pos hr])
        exact anaAdd (ana_log_comp hra hr) (anaMul analyticAt_const (ana_proj 2 x))
      have hsame_arc (q : Point) (hq : q ∈ R.act ⁻¹' ball p δ) :
          arc (Helix.scaled k θ) (Helix.level k) (R.act ⁻¹' ball p δ) q =
          arc (a ∘ R.act) (b ∘ R.act) (R.act ⁻¹' ball p δ) q := by
        have hfib_eq : Heat.Flows.fibre (Helix.scaled k θ) (Helix.level k) (R.act ⁻¹' ball p δ) q =
            Heat.Flows.fibre (r ∘ R.act) (s ∘ R.act) (R.act ⁻¹' ball p δ) q := by
          ext z; constructor
          · rintro ⟨hz,h1,h2⟩
            have := pair_eq_iff.mp ((hsm.pair hz hq).mpr (pair_eq_iff.mpr ⟨h1,h2⟩))
            exact ⟨hz,this.1,this.2⟩
          · rintro ⟨hz,h1,h2⟩
            have := pair_eq_iff.mp ((hsm.pair hz hq).mp (pair_eq_iff.mpr ⟨h1,h2⟩))
            exact ⟨hz,this.1,this.2⟩
        have h1 : arc (Helix.scaled k θ) (Helix.level k) (R.act ⁻¹' ball p δ) q =
            arc (r ∘ R.act) (s ∘ R.act) (R.act ⁻¹' ball p δ) q := by
          change connectedComponentIn _ q = connectedComponentIn _ q; rw [hfib_eq]
        obtain ⟨t₁,ht₁,t₂,ht₂,hrq⟩ := Snapshot.spanning_pair (hpull_sys.spans q hq)
        have hc1 := hpull_sys.change ht₁ ht₂ hq hrq
        have hc2 := (R.system hsys_loc).change ht₁ ht₂ hq hrq
        exact h1.trans (hc2.1.trans hc1.1.symm)
      have hcheck (u_v : Point) (hu_v : TranslatesSystem B I a b u u_v) :
          R.Oᵀ *ᵥ u_v = Motion.north ∨ R.Oᵀ *ᵥ u_v = -Motion.north := by
        have hunit : (R.Oᵀ *ᵥ u_v) ⬝ᵥ (R.Oᵀ *ᵥ u_v) = 1 := by
          rw [dotProduct_mulVec,vecMul_transpose,Matrix.mulVec_mulVec,R.orth,Matrix.one_mulVec,hu_v.1]
        have hts : TranslatesSystem (R.act ⁻¹' ball p δ) I (a ∘ R.act) (b ∘ R.act)
            (fun t => u t ∘ R.act) (R.Oᵀ *ᵥ u_v) := by
          refine ⟨hunit,fun t ht q hq x hx y hy => ?_⟩
          have hD_eq (z : Point) (hz : z ∈ R.act ⁻¹' ball p δ) :
              D (R.Oᵀ *ᵥ u_v) (u t ∘ R.act) z = D u_v (u t) (R.act z) := by
            have hta := hsys.analytic t ht (R.act z) (hsubB hz)
            rw [D_grad _ (hta.comp (R.analytic z)),R.grad_at hta.differentiableAt,R.scalar,D_grad _ hta]
          have hmaps (z : Point) (hz : z ∈ arc (a ∘ R.act) (b ∘ R.act) (R.act ⁻¹' ball p δ) q) :
              R.act z ∈ arc a b B (R.act q) := by
            have hc : IsPreconnected (R.act '' arc (a ∘ R.act) (b ∘ R.act) (R.act ⁻¹' ball p δ) q) :=
              isPreconnected_connectedComponentIn.image R.act R.cont.continuousOn
            refine hc.subset_connectedComponentIn ⟨q,mem_arc _ _ hq,rfl⟩ ?_ ⟨z,hz,rfl⟩
            rintro _ ⟨w',hw',rfl⟩
            exact ⟨hsubB (on_arc hw').1,(on_arc hw').2.1,(on_arc hw').2.2⟩
          rw [hD_eq x (on_arc hx).1,hD_eq y (on_arc hy).1]
          exact hu_v.2 t ht (R.act q) (hsubB hq) (R.act x) (hmaps x hx) (R.act y) (hmaps y hy)
        have hbas := (basic_of_system_pair hpull_sys ha_hx hb_hx hreg_hx hsame_arc hts).2
        exact helix_unique_dir hk hθ ⟨R.rev.act p,by rw [mem_preimage,R.act_rev]; exact mem_ball hδ⟩
          hunit hbas
      exact ⟨R,hcheck w ‹_›,hcheck⟩
  obtain ⟨v₀,hv₀⟩ := (Vertical.alternatives hline horth hsys_loc hi (mem_ball hδ)).resolve_left
    (hnot_dep p (mem_ball hδ))
  obtain ⟨v,hv_loc⟩ := translates_of_projects hv₀
  have hv_B : Translates B a b v := by
    refine ⟨hv_loc.1,fun f hf hbas => ?_⟩
    have hf_loc : AnalyticOnNhd ℝ f (ball p δ) := fun z hz => hf z (hsubB hz)
    have hbas_loc : basicOnArcs a b (ball p δ) f :=
      fun q hq x hx y hy => hbas q (hsubB hq) x (Snapshot.arc_subset hsubB hq hx)
        y (Snapshot.arc_subset hsubB hq hy)
    have hDv_ab_loc : basicOnArcs a b (ball p δ) (D v f) :=
      (hbas_iff _).mpr (hv_loc.2 f hf_loc ((hbas_iff f).mp hbas_loc))
    have hana_D : AnalyticOnNhd ℝ (D v f) B := fun z hz => anaD (hf z hz) v
    have hZ_pair {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I)
        (hact : Active B (u t₁) (u t₂)) : ∀ z ∈ B, Z (u t₁) (u t₂) (D v f) z = 0 := by
      obtain ⟨w₀,hw₀,hreg₀⟩ := hact
      obtain ⟨z₀,hz₀_ball,hz₀_reg⟩ : ∃ z₀ ∈ ball p δ, regular (u t₁) (u t₂) z₀ := by
        by_contra! hall
        have hz_all : ∀ w ∈ B, Heat.Helmholtz.tangent (u t₁) (u t₂) w = 0 :=
          fun w hw => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (f := Heat.Helmholtz.tangent (u t₁) (u t₂))
            (fun z hz => anaTangent (hsys.analytic t₁ ht₁ z hz) (hsys.analytic t₂ ht₂ z hz))
            hsys.conn (hsubB (mem_ball hδ))
            (Filter.Eventually.mono ((open_ball p δ).mem_nhds (mem_ball hδ)) fun z hz => not_not.mp (hall z hz)) hw
        exact hreg₀ (hz_all w₀ hw₀)
      let S₀ : Set Point := {z ∈ ball p δ | regular (u t₁) (u t₂) z}
      have hS₀o : IsOpen S₀ := isOpen_iff_mem_nhds.mpr fun z hz =>
        Filter.inter_mem ((open_ball p δ).mem_nhds hz.1)
          ((anaTangent (hsys.analytic t₁ ht₁ z (hsubB hz.1))
            (hsys.analytic t₂ ht₂ z (hsubB hz.1))).continuousAt.eventually_ne hz.2)
      have hZ_loc : ∀ᶠ z in 𝓝 z₀, Z (u t₁) (u t₂) (D v f) z = 0 :=
        Filter.Eventually.mono (hS₀o.mem_nhds ⟨hz₀_ball,hz₀_reg⟩) fun z hz => by
          have hbas_u : basicOnArcs (u t₁) (u t₂) S₀ (D v f) := by
            intro q hq x hx y hy
            have ha1 : x ∈ arc (u t₁) (u t₂) (ball p δ) q := Snapshot.arc_subset (fun _ (hw : _ ∈ S₀) => hw.1) hq hx
            have ha2 : y ∈ arc (u t₁) (u t₂) (ball p δ) q := Snapshot.arc_subset (fun _ (hw : _ ∈ S₀) => hw.1) hq hy
            have hcq := hsys_ab_loc.toChart.change (fun w hw => hsys.smooth ht₁ w (hsubB hw))
              (fun w hw => hsys.smooth ht₂ w (hsubB hw))
              (fun q' hq' x' hx' y' hy' => hsys.basic t₁ ht₁ q' (hsubB hq') x' (Snapshot.arc_subset hsubB hq' hx') y' (Snapshot.arc_subset hsubB hq' hy'))
              (fun q' hq' x' hx' y' hy' => hsys.basic t₂ ht₂ q' (hsubB hq') x' (Snapshot.arc_subset hsubB hq' hx') y' (Snapshot.arc_subset hsubB hq' hy'))
              hq.1 hq.2
            exact hDv_ab_loc q hq.1 x (show x ∈ arc a b (ball p δ) q by rw [hcq.1]; exact ha1)
              y (show y ∈ arc a b (ball p δ) q by rw [hcq.1]; exact ha2)
          exact Z_eq_zero_of_basicOnArcs hS₀o
            (fun w hw => hsys.analytic t₁ ht₁ w (hsubB hw.1))
            (fun w hw => hsys.analytic t₂ ht₂ w (hsubB hw.1))
            (fun w hw => hana_D w (hsubB hw.1)) hbas_u hz
      have hZ_ana : AnalyticOnNhd ℝ (Z (u t₁) (u t₂) (D v f)) B := fun z hz =>
        anaZ (hsys.analytic t₁ ht₁ z hz) (hsys.analytic t₂ ht₂ z hz) (hana_D z hz)
      exact fun z hz => hZ_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hsys.conn (hsubB hz₀_ball) hZ_loc hz
    intro q hq x hx y hy
    let A : Set Point := arc a b B q
    have hstep {z : Point} (hz : z ∈ A) : ∀ᶠ w in 𝓝 z, w ∈ A → D v f w = D v f z := by
      have hzB : z ∈ B := (on_arc hz).1
      obtain ⟨t₁,ht₁,t₂,ht₂,hrz⟩ := Snapshot.spanning_pair (hsys.spans z hzB)
      have hZall := hZ_pair ht₁ ht₂ ⟨z,hzB,hrz⟩
      let Uz : Set Point := {w ∈ B | regular (u t₁) (u t₂) w}
      have hUzo : IsOpen Uz := isOpen_iff_mem_nhds.mpr fun w hw =>
        Filter.inter_mem (hsys.dom.mem_nhds hw.1)
          ((anaTangent (hsys.analytic t₁ ht₁ w hw.1) (hsys.analytic t₂ ht₂ w hw.1)).continuousAt.eventually_ne hw.2)
      have hchz : Snapshot.Chart Uz (u t₁) (u t₂) :=
        ⟨hUzo,fun w hw => (hsys.analytic t₁ ht₁ w hw.1).contDiffAt,
          fun w hw => (hsys.analytic t₂ ht₂ w hw.1).contDiffAt,fun _ hw => hw.2⟩
      obtain ⟨N,hN,hN_same⟩ := hchz.near_diagonal ⟨hzB,hrz⟩
      filter_upwards [hUzo.mem_nhds ⟨hzB,hrz⟩,hN] with w hwU hwN hwA
      have hpair : pair (u t₁) (u t₂) z = pair (u t₁) (u t₂) w :=
        pair_eq_iff.mpr
          ⟨hsys.basic t₁ ht₁ q hq z hz w hwA,hsys.basic t₂ ht₂ q hq z hz w hwA⟩
      have hw_arc : w ∈ arc (u t₁) (u t₂) Uz z := hN_same z (mem_of_mem_nhds hN) w hwN hpair
      have hregA : RegularArc (u t₁) (u t₂) Uz z :=
        ⟨hUzo,⟨hzB,hrz⟩,fun p' hp' => hsys.analytic t₁ ht₁ p' hp'.1,
          fun p' hp' => hsys.analytic t₂ ht₂ p' hp'.1,
          fun p' hp' => (show p' ∈ Uz from (on_arc hp').1).2⟩
      have hc := hregA.constant (f := D v f)
        (fun p' hp' => hana_D p' (show p' ∈ Uz from (on_arc hp').1).1)
        (fun p' hp' => hZall p' (show p' ∈ Uz from (on_arc hp').1).1)
      exact (hc w hw_arc).trans (hc z (mem_arc _ _ ⟨hzB,hrz⟩)).symm
    have hconst (z : Point) (hz : z ∈ A) : D v f z = D v f q := by
      by_contra hne
      let O₁ : Set Point := ⋃ w ∈ {p' ∈ A | D v f p' = D v f q}, interior {p' | p' ∈ A → D v f p' = D v f w}
      let O₂ : Set Point := ⋃ w ∈ {p' ∈ A | D v f p' ≠ D v f q}, interior {p' | p' ∈ A → D v f p' = D v f w}
      have hO₁ : IsOpen O₁ := isOpen_biUnion fun _ _ => isOpen_interior
      have hO₂ : IsOpen O₂ := isOpen_biUnion fun _ _ => isOpen_interior
      obtain ⟨u',huA,hu1,hu2⟩ := isPreconnected_connectedComponentIn O₁ O₂ hO₁ hO₂
        (fun w hw => by
          by_cases he : D v f w = D v f q
          · left; simp only [O₁,mem_iUnion,exists_prop]
            exact ⟨w,⟨hw,he⟩,mem_interior_iff_mem_nhds.mpr (hstep hw)⟩
          · right; simp only [O₂,mem_iUnion,exists_prop]
            exact ⟨w,⟨hw,he⟩,mem_interior_iff_mem_nhds.mpr (hstep hw)⟩)
        ⟨q,mem_arc _ _ hq,by
          simp only [O₁,mem_iUnion,exists_prop]
          exact ⟨q,⟨mem_arc _ _ hq,rfl⟩,mem_interior_iff_mem_nhds.mpr (hstep (mem_arc _ _ hq))⟩⟩
        ⟨z,hz,by
          simp only [O₂,mem_iUnion,exists_prop]
          exact ⟨z,⟨hz,hne⟩,mem_interior_iff_mem_nhds.mpr (hstep hz)⟩⟩
      simp only [O₁,O₂,mem_iUnion,exists_prop] at hu1 hu2
      obtain ⟨w₁,⟨_,hw₁⟩,h1⟩ := hu1
      obtain ⟨w₂,⟨_,hw₂⟩,h2⟩ := hu2
      exact hw₂ ((interior_subset h2 huA).symm.trans ((interior_subset h1 huA).trans hw₁))
    exact (hconst x hx).trans (hconst y hy).symm
  have hv_sys : TranslatesSystem B I a b u v :=
    ⟨hv_B.1,fun t ht => hv_B.2 (u t) (hsys.analytic t ht) (hsys.basic t ht)⟩
  refine ⟨v,hv_B,hv_sys,fun w hw => ?_⟩
  obtain ⟨R,hRv,hRall⟩ := huniq_dir v hv_sys
  have hRw := hRall w hw
  have hinj (u₁ u₂ : Point) (he : R.Oᵀ *ᵥ u₁ = R.Oᵀ *ᵥ u₂) : u₁ = u₂ := by
    have := congrArg (R.O *ᵥ ·) he
    simpa [Matrix.mulVec_mulVec,R.orth,Matrix.one_mulVec] using this
  rcases hRw with h1 | h1 <;> rcases hRv with h2 | h2
  · left; exact hinj w v (h1.trans h2.symm)
  · right; exact hinj w (-v) (by rw [Matrix.mulVec_neg,h1,h2,neg_neg])
  · right; exact hinj w (-v) (by rw [Matrix.mulVec_neg,h1,h2])
  · left; exact hinj w v (h1.trans h2.symm)

end Moving.Spatial.Parabolic
end Heat.Flows
