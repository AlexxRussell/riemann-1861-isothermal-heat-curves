module

public import Heat.Flows.SurfaceHierarchy
public import Heat.Flows.ParabolicChart
public import Heat.Flows.SnapshotSystem
public import Mathlib.Topology.Constructions

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology ContDiff

namespace Snapshot
open Heat.Helmholtz

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

/-- The snapshot-germ étale equivalence relation `E_rel` on `B`
(`thm:surfaces(1)`): `(x, y) ∈ ERel u I B` iff some snapshot pair
`(u t₁, u t₂)` is regular at both `x` and `y`, takes the same value
there, and admits open neighbourhoods `U ⊆ B` of `x`, `V ⊆ B` of `y`,
and `W ⊆ Labels` of `pair (u t₁) (u t₂) x` (independent of `t`) such
that every snapshot `u t` (`t ∈ I`) factors through a common
real-analytic function `f : W → ℝ` on both `U` and `V`. -/
def ERel (u : ℝ → Scalar) (I : Set ℝ) (B : Set Point) (x y : Point) : Prop :=
  x ∈ B ∧ y ∈ B ∧
  ∃ t₁ ∈ I, ∃ t₂ ∈ I, ∃ (U V : Set Point) (W : Set Labels),
    IsOpen U ∧ IsOpen V ∧ IsOpen W ∧
    x ∈ U ∧ y ∈ V ∧ U ⊆ B ∧ V ⊆ B ∧
    pair (u t₁) (u t₂) x = pair (u t₁) (u t₂) y ∧
    pair (u t₁) (u t₂) x ∈ W ∧
    (∀ z ∈ U, regular (u t₁) (u t₂) z ∧ pair (u t₁) (u t₂) z ∈ W) ∧
    (∀ z ∈ V, regular (u t₁) (u t₂) z ∧ pair (u t₁) (u t₂) z ∈ W) ∧
    ∀ t ∈ I, ∃ f : Labels → ℝ, AnalyticOnNhd ℝ f W ∧
      EqOn (u t) (f ∘ pair (u t₁) (u t₂)) U ∧
      EqOn (u t) (f ∘ pair (u t₁) (u t₂)) V

private lemma pair_ana_pt {f g : Scalar} {x : Point}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (pair f g) x :=
  (contDiffAt_pi.mpr fun i => by
    fin_cases i
    · exact hf.contDiffAt (n := ω)
    · exact hg.contDiffAt (n := ω)).analyticAt

/-- Every regular real-analytic pair `(f, g)` at `x` admits a local
real-analytic right-inverse `σ : Labels → Point` with `σ (pair f g x) = x`
and `pair f g ∘ σ = id` near `pair f g x`. -/
lemma analytic_pair_section {f g : Scalar} {x : Point}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hr : regular f g x) :
    ∃ σ : Labels → Point, AnalyticAt ℝ σ (pair f g x) ∧
      σ (pair f g x) = x ∧
      (pair f g ∘ σ =ᶠ[𝓝 (pair f g x)] id) := by
  obtain ⟨i,hi⟩ := regular_coordinate hr
  let c : Scalar := fun z => z i
  have hc : ContDiffAt ℝ ω c x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt
  obtain ⟨L,hL⟩ := triple_invertible (hf.contDiffAt (n := 2)) (hg.contDiffAt (n := 2))
    (hc.of_le (by decide)) hi
  have htrip : ContDiffAt ℝ ω (tripleMap f g c) x :=
    contDiffAt_pi.mpr fun j => by
      fin_cases j
      · exact hf.contDiffAt (n := ω)
      · exact hg.contDiffAt (n := ω)
      · exact hc
  let F := htrip.localInverse hL (by decide)
  have hF_ana : AnalyticAt ℝ F (tripleMap f g c x) :=
    (htrip.to_localInverse hL (by decide)).analyticAt
  have hF_self : F (tripleMap f g c x) = x :=
    htrip.localInverse_apply_image hL (by decide)
  have hF_rinv : ∀ᶠ w in 𝓝 (tripleMap f g c x), tripleMap f g c (F w) = w :=
    (htrip.hasStrictFDerivAt hL (by decide)).eventually_right_inverse
  let ins : Labels → Point := fun q => ![q 0, q 1, x i]
  have hins_ana : AnalyticAt ℝ ins (pair f g x) :=
    (contDiffAt_pi.mpr fun j => by
      fin_cases j
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffAt
      · exact contDiffAt_const).analyticAt
  have hins_val : ins (pair f g x) = tripleMap f g c x := by
    funext j; fin_cases j <;> rfl
  let σ : Labels → Point := F ∘ ins
  refine ⟨σ,AnalyticAt.comp (g := F) (f := ins) (by rwa [hins_val]) hins_ana,
    by simp [σ,hins_val,hF_self],?_⟩
  have hev := hins_ana.continuousAt.eventually (by rwa [hins_val] : ∀ᶠ w in 𝓝 (ins (pair f g x)),
    tripleMap f g c (F w) = w)
  exact hev.mono fun q hq => by
    funext j; fin_cases j
    · exact congrFun hq 0
    · exact congrFun hq 1

/-- Every regular `C²` chart `(a, b)` maps open subsets of `B` to open
subsets of `Labels`. -/
lemma Chart.pair_open_map (h : Chart B a b) {U : Set Point} (hU : IsOpen U) (hsub : U ⊆ B) :
    IsOpen (pair a b '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hxB := hsub hx
  obtain ⟨i,hi⟩ := regular_coordinate (h.reg x hxB)
  let c : Scalar := fun z => z i
  have hc : ContDiffAt ℝ 2 c x := by unfold c; fun_prop
  obtain ⟨F,hFx,hFc,_,hrinv⟩ := chart_inverse (h.left x hxB) (h.right x hxB) hc hi
  let ins : Labels → Point := fun q => ![q 0, q 1, x i]
  have hins_cont : Continuous ins := by
    apply continuous_pi; intro j; fin_cases j
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  have hins_val : ins (pair a b x) = tripleMap a b c x := by
    funext j; fin_cases j <;> rfl
  let σ : Labels → Point := F ∘ ins
  have hσ_cont : ContinuousAt σ (pair a b x) :=
    (hins_val ▸ hFc.continuousAt).comp hins_cont.continuousAt
  have hσU : ∀ᶠ q in 𝓝 (pair a b x), σ q ∈ U :=
    hσ_cont.eventually (by simp [σ,hins_val,hFx]; exact hU.mem_nhds hx)
  have hσr : ∀ᶠ q in 𝓝 (pair a b x), tripleMap a b c (σ q) = ins q :=
    hins_cont.continuousAt.eventually (by rwa [hins_val])
  filter_upwards [hσU,hσr] with q hqU hqr
  refine ⟨σ q,hqU,?_⟩
  funext j; fin_cases j
  · exact congrFun hqr 0
  · exact congrFun hqr 1

/-- Local snapshot factorization on a common flow box around `x`. -/
lemma System.local_factor (h : System B I a b u) {x : Point} (hx : x ∈ B) :
    ∃ t₁ ∈ I, ∃ t₂ ∈ I, ∃ (U : Set Point) (W : Set Labels),
      IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ U ⊆ B ∧ pair (u t₁) (u t₂) x ∈ W ∧
      (∀ z ∈ U, regular (u t₁) (u t₂) z ∧ pair (u t₁) (u t₂) z ∈ W) ∧
      ∀ t ∈ I, ∃ f : Labels → ℝ, AnalyticOnNhd ℝ f W ∧
        EqOn (u t) (f ∘ pair (u t₁) (u t₂)) U := by
  obtain ⟨t₁,ht₁,t₂,ht₂,hr⟩ := spanning_pair (h.spans x hx)
  have h1 := h.analytic t₁ ht₁ x hx
  have h2 := h.analytic t₂ ht₂ x hx
  obtain ⟨σ,hσ,hσx,hσr⟩ := analytic_pair_section h1 h2 hr
  let U₀ : Set Point := {z ∈ B | regular (u t₁) (u t₂) z}
  have hU₀o : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun z hz =>
    Filter.inter_mem (h.dom.mem_nhds hz.1)
      ((anaTangent (h.analytic t₁ ht₁ z hz.1) (h.analytic t₂ ht₂ z hz.1)).continuousAt.eventually_ne hz.2)
  have hch₀ : Chart U₀ (u t₁) (u t₂) :=
    ⟨hU₀o,fun z hz => (h.analytic t₁ ht₁ z hz.1).contDiffAt,
      fun z hz => (h.analytic t₂ ht₂ z hz.1).contDiffAt,fun _ hz => hz.2⟩
  obtain ⟨V,hV,hv_same⟩ := hch₀.near_diagonal ⟨hx,hr⟩
  have hgoodW : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) x),
      AnalyticAt ℝ σ q ∧ σ q ∈ U₀ ∧ σ q ∈ V ∧ (pair (u t₁) (u t₂) ∘ σ) q = q :=
    hσ.eventually_analyticAt.and
      ((hσ.continuousAt.eventually (by rw [hσx]; exact hU₀o.mem_nhds ⟨hx,hr⟩)).and
        ((hσ.continuousAt.eventually (by rw [hσx]; exact hV)).and hσr))
  obtain ⟨W,hWsub,hWo,hpW⟩ := mem_nhds_iff.mp hgoodW
  have hpc := pair_continuous h1.continuousAt h2.continuousAt
  have hgoodU : ∀ᶠ z in 𝓝 x,
      z ∈ U₀ ∧ z ∈ V ∧ pair (u t₁) (u t₂) z ∈ W :=
    Filter.Eventually.and (hU₀o.mem_nhds ⟨hx,hr⟩)
      (Filter.Eventually.and hV (hpc.eventually (hWo.mem_nhds hpW)))
  obtain ⟨U,hUsub,hUo,hxU⟩ := mem_nhds_iff.mp hgoodU
  refine ⟨t₁,ht₁,t₂,ht₂,U,W,hUo,hWo,hxU,fun z hz => (hUsub hz).1.1,hpW,
    fun z hz => ⟨(hUsub hz).1.2,(hUsub hz).2.2⟩,fun t ht => ?_⟩
  let f : Labels → ℝ := u t ∘ σ
  refine ⟨f,fun q hq => AnalyticAt.comp (g := u t) (f := σ)
      (h.analytic t ht (σ q) (hWsub hq).2.1.1) (hWsub hq).1,fun z hz => ?_⟩
  obtain ⟨hzU₀,hzV,hzW⟩ := hUsub hz
  obtain ⟨_,hσU₀,hσV,hσeq⟩ := hWsub hzW
  have hch := h.toChart.change (h.smooth ht₁) (h.smooth ht₂) (h.basic t₁ ht₁)
    (h.basic t₂ ht₂) hzU₀.1 hzU₀.2
  have hs_arc : σ (pair (u t₁) (u t₂) z) ∈ arc (u t₁) (u t₂) U₀ z :=
    hv_same z hzV (σ (pair (u t₁) (u t₂) z)) hσV hσeq.symm
  have hs_ab : σ (pair (u t₁) (u t₂) z) ∈ arc a b B z := by
    rw [hch.1]
    exact arc_subset (fun _ (hw : _ ∈ U₀) => hw.1) hzU₀ hs_arc
  exact h.basic t ht z hzU₀.1 z (mem_arc a b hzU₀.1) (σ (pair (u t₁) (u t₂) z)) hs_ab

lemma ERel.refl (h : System B I a b u) {x : Point} (hx : x ∈ B) : ERel u I B x x := by
  obtain ⟨t₁,ht₁,t₂,ht₂,U,W,hUo,hWo,hxU,hUB,hpW,hUW,hfac⟩ := h.local_factor hx
  exact ⟨hx,hx,t₁,ht₁,t₂,ht₂,U,U,W,hUo,hUo,hWo,hxU,hxU,hUB,hUB,rfl,hpW,hUW,hUW,
    fun t ht => let ⟨f,hf,he⟩ := hfac t ht; ⟨f,hf,he,he⟩⟩

lemma ERel.symm {x y : Point} (hxy : ERel u I B x y) : ERel u I B y x := by
  obtain ⟨hx,hy,t₁,ht₁,t₂,ht₂,U,V,W,hUo,hVo,hWo,hxU,hyV,hUB,hVB,hp,hpW,hUW,hVW,hfac⟩ := hxy
  exact ⟨hy,hx,t₁,ht₁,t₂,ht₂,V,U,W,hVo,hUo,hWo,hyV,hxU,hVB,hUB,hp.symm,hp ▸ hpW,hVW,hUW,
    fun t ht => let ⟨f,hf,he1,he2⟩ := hfac t ht; ⟨f,hf,he2,he1⟩⟩

private lemma det_of_factor {f₁ f₂ g₁ g₂ : Scalar} {Φ : Labels → Labels} {x : Point}
    (h1 : DifferentiableAt ℝ f₁ x) (h2 : DifferentiableAt ℝ f₂ x)
    (hΦ : DifferentiableAt ℝ Φ (pair f₁ f₂ x))
    (heq : pair g₁ g₂ =ᶠ[𝓝 x] Φ ∘ pair f₁ f₂)
    (hr : regular g₁ g₂ x) :
    fderiv ℝ Φ (pair f₁ f₂ x) e₁ 0 * fderiv ℝ Φ (pair f₁ f₂ x) e₂ 1 -
      fderiv ℝ Φ (pair f₁ f₂ x) e₁ 1 * fderiv ℝ Φ (pair f₁ f₂ x) e₂ 0 ≠ 0 := by
  have hg1 : g₁ =ᶠ[𝓝 x] (fun q => Φ q 0) ∘ pair f₁ f₂ := heq.mono fun z hz => congrFun hz 0
  have hg2 : g₂ =ᶠ[𝓝 x] (fun q => Φ q 1) ∘ pair f₁ f₂ := heq.mono fun z hz => congrFun hz 1
  have hΦ0 : DifferentiableAt ℝ (fun q : Labels => Φ q 0) (pair f₁ f₂ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt.comp _ hΦ
  have hΦ1 : DifferentiableAt ℝ (fun q : Labels => Φ q 1) (pair f₁ f₂ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt.comp _ hΦ
  have hc0 (v : Labels) : fderiv ℝ (fun q : Labels => Φ q 0) (pair f₁ f₂ x) v =
      fderiv ℝ Φ (pair f₁ f₂ x) v 0 := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp
      (pair f₁ f₂ x) hΦ.hasFDerivAt
    exact congrArg (fun L : Labels →L[ℝ] ℝ => L v) this.fderiv
  have hc1 (v : Labels) : fderiv ℝ (fun q : Labels => Φ q 1) (pair f₁ f₂ x) v =
      fderiv ℝ Φ (pair f₁ f₂ x) v 1 := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp
      (pair f₁ f₂ x) hΦ.hasFDerivAt
    exact congrArg (fun L : Labels →L[ℝ] ℝ => L v) this.fderiv
  have hgr1 : gradient g₁ x =
      fderiv ℝ Φ (pair f₁ f₂ x) e₁ 0 • gradient f₁ x +
      fderiv ℝ Φ (pair f₁ f₂ x) e₂ 0 • gradient f₂ x := by
    rw [grad_congr hg1,grad_chain h1 h2 hΦ0,hc0 e₁,hc0 e₂]
  have hgr2 : gradient g₂ x =
      fderiv ℝ Φ (pair f₁ f₂ x) e₁ 1 • gradient f₁ x +
      fderiv ℝ Φ (pair f₁ f₂ x) e₂ 1 • gradient f₂ x := by
    rw [grad_congr hg2,grad_chain h1 h2 hΦ1,hc1 e₁,hc1 e₂]
  have hdet' := ((regular_transform hgr1 hgr2).mp hr).1
  rwa [mul_comm (fderiv ℝ Φ (pair f₁ f₂ x) e₂ 0)] at hdet'

private lemma regular_of_factor {f₁ f₂ g₁ g₂ : Scalar} {Φ : Labels → Labels} {x : Point}
    (h1 : DifferentiableAt ℝ f₁ x) (h2 : DifferentiableAt ℝ f₂ x)
    (hΦ : DifferentiableAt ℝ Φ (pair f₁ f₂ x))
    (heq : pair g₁ g₂ =ᶠ[𝓝 x] Φ ∘ pair f₁ f₂)
    (hr : regular f₁ f₂ x)
    (hdet : fderiv ℝ Φ (pair f₁ f₂ x) e₁ 0 * fderiv ℝ Φ (pair f₁ f₂ x) e₂ 1 -
      fderiv ℝ Φ (pair f₁ f₂ x) e₁ 1 * fderiv ℝ Φ (pair f₁ f₂ x) e₂ 0 ≠ 0) :
    regular g₁ g₂ x := by
  have hg1 : g₁ =ᶠ[𝓝 x] (fun q => Φ q 0) ∘ pair f₁ f₂ := heq.mono fun z hz => congrFun hz 0
  have hg2 : g₂ =ᶠ[𝓝 x] (fun q => Φ q 1) ∘ pair f₁ f₂ := heq.mono fun z hz => congrFun hz 1
  have hΦ0 : DifferentiableAt ℝ (fun q : Labels => Φ q 0) (pair f₁ f₂ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt.comp _ hΦ
  have hΦ1 : DifferentiableAt ℝ (fun q : Labels => Φ q 1) (pair f₁ f₂ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt.comp _ hΦ
  have hc0 (v : Labels) : fderiv ℝ (fun q : Labels => Φ q 0) (pair f₁ f₂ x) v =
      fderiv ℝ Φ (pair f₁ f₂ x) v 0 := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp
      (pair f₁ f₂ x) hΦ.hasFDerivAt
    exact congrArg (fun L : Labels →L[ℝ] ℝ => L v) this.fderiv
  have hc1 (v : Labels) : fderiv ℝ (fun q : Labels => Φ q 1) (pair f₁ f₂ x) v =
      fderiv ℝ Φ (pair f₁ f₂ x) v 1 := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp
      (pair f₁ f₂ x) hΦ.hasFDerivAt
    exact congrArg (fun L : Labels →L[ℝ] ℝ => L v) this.fderiv
  have hgr1 : gradient g₁ x =
      fderiv ℝ Φ (pair f₁ f₂ x) e₁ 0 • gradient f₁ x +
      fderiv ℝ Φ (pair f₁ f₂ x) e₂ 0 • gradient f₂ x := by
    rw [grad_congr hg1,grad_chain h1 h2 hΦ0,hc0 e₁,hc0 e₂]
  have hgr2 : gradient g₂ x =
      fderiv ℝ Φ (pair f₁ f₂ x) e₁ 1 • gradient f₁ x +
      fderiv ℝ Φ (pair f₁ f₂ x) e₂ 1 • gradient f₂ x := by
    rw [grad_congr hg2,grad_chain h1 h2 hΦ1,hc1 e₁,hc1 e₂]
  exact (regular_transform hgr1 hgr2).mpr
    ⟨by rwa [mul_comm (fderiv ℝ Φ (pair f₁ f₂ x) e₂ 0)],hr⟩

lemma ERel.trans (h : System B I a b u) {x y z : Point}
    (hxy : ERel u I B x y) (hyz : ERel u I B y z) : ERel u I B x z := by
  obtain ⟨hx,hy,t₁,ht₁,t₂,ht₂,U₁,V₁,W₁,hU₁o,hV₁o,hW₁o,hxU₁,hyV₁,hU₁B,hV₁B,hp₁,hp₁W,hU₁W,hV₁W,hfac₁⟩ := hxy
  obtain ⟨_,hz,s₁,hs₁,s₂,hs₂,U₂,V₂,W₂,hU₂o,hV₂o,hW₂o,hyU₂,hzV₂,hU₂B,hV₂B,hp₂,hp₂W,hU₂W,hV₂W,hfac₂⟩ := hyz
  obtain ⟨g₁,hg₁_ana,hg₁x,hg₁y⟩ := hfac₁ s₁ hs₁
  obtain ⟨g₂,hg₂_ana,hg₂x,hg₂y⟩ := hfac₁ s₂ hs₂
  let Φ : Labels → Labels := fun q => ![g₁ q, g₂ q]
  have hΦ_ana : AnalyticOnNhd ℝ Φ W₁ := fun q hq =>
    (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (hg₁_ana q hq).contDiffAt (n := ω)
      · exact (hg₂_ana q hq).contDiffAt (n := ω)).analyticAt
  have hΦ_eq_U₁ : EqOn (pair (u s₁) (u s₂)) (Φ ∘ pair (u t₁) (u t₂)) U₁ := fun w hw => by
    funext i; fin_cases i
    · exact hg₁x hw
    · exact hg₂x hw
  have hΦ_eq_V₁ : EqOn (pair (u s₁) (u s₂)) (Φ ∘ pair (u t₁) (u t₂)) V₁ := fun w hw => by
    funext i; fin_cases i
    · exact hg₁y hw
    · exact hg₂y hw
  have hΦ_val : Φ (pair (u t₁) (u t₂) y) = pair (u s₁) (u s₂) y := (hΦ_eq_V₁ hyV₁).symm
  have hopen_y : IsOpen (pair (u t₁) (u t₂) '' (V₁ ∩ U₂)) :=
    Chart.pair_open_map ⟨hV₁o.inter hU₂o,
      fun w hw => (h.analytic t₁ ht₁ w (hV₁B hw.1)).contDiffAt,
      fun w hw => (h.analytic t₂ ht₂ w (hV₁B hw.1)).contDiffAt,
      fun w hw => (hV₁W w hw.1).1⟩ (hV₁o.inter hU₂o) Subset.rfl
  let W₁' : Set Labels := W₁ ∩ pair (u t₁) (u t₂) '' (V₁ ∩ U₂) ∩ Φ ⁻¹' W₂
  have hW₁'o : IsOpen W₁' :=
    isOpen_iff_mem_nhds.mpr fun q hq =>
      Filter.inter_mem
        (Filter.inter_mem (hW₁o.mem_nhds hq.1.1) (hopen_y.mem_nhds hq.1.2))
        ((hΦ_ana q hq.1.1).continuousAt.preimage_mem_nhds (hW₂o.mem_nhds hq.2))
  have hp_in_W₁' : pair (u t₁) (u t₂) x ∈ W₁' := by
    refine ⟨⟨hp₁W,hp₁ ▸ ⟨y,⟨hyV₁,hyU₂⟩,rfl⟩⟩,?_⟩
    change Φ (pair (u t₁) (u t₂) x) ∈ W₂
    rw [hp₁,hΦ_val]; exact hp₂W
  let U₁' : Set Point := U₁ ∩ pair (u t₁) (u t₂) ⁻¹' W₁'
  have hU₁'o : IsOpen U₁' :=
    isOpen_iff_mem_nhds.mpr fun w hw =>
      Filter.inter_mem (hU₁o.mem_nhds hw.1)
        ((pair_continuous (h.analytic t₁ ht₁ w (hU₁B hw.1)).continuousAt
          (h.analytic t₂ ht₂ w (hU₁B hw.1)).continuousAt).preimage_mem_nhds (hW₁'o.mem_nhds hw.2))
  have hxU₁' : x ∈ U₁' := ⟨hxU₁,hp_in_W₁'⟩
  have hpair_xz : pair (u s₁) (u s₂) x = pair (u s₁) (u s₂) z := by
    rw [hΦ_eq_U₁ hxU₁,Function.comp_apply,hp₁,hΦ_val,hp₂]
  have hreg_U₁' (w : Point) (hw : w ∈ U₁') : regular (u s₁) (u s₂) w := by
    obtain ⟨y',⟨hy'V₁,hy'U₂⟩,hy'eq⟩ := hw.2.1.2
    have hdet := det_of_factor (h.analytic t₁ ht₁ y' (hV₁B hy'V₁)).differentiableAt
      (h.analytic t₂ ht₂ y' (hV₁B hy'V₁)).differentiableAt
      (hΦ_ana _ (hV₁W y' hy'V₁).2).differentiableAt
      (hΦ_eq_V₁.eventuallyEq_of_mem (hV₁o.mem_nhds hy'V₁)) (hU₂W y' hy'U₂).1
    rw [hy'eq] at hdet
    exact regular_of_factor (h.analytic t₁ ht₁ w (hU₁B hw.1)).differentiableAt
      (h.analytic t₂ ht₂ w (hU₁B hw.1)).differentiableAt
      (hΦ_ana _ (hU₁W w hw.1).2).differentiableAt
      (hΦ_eq_U₁.eventuallyEq_of_mem (hU₁o.mem_nhds hw.1)) (hU₁W w hw.1).1 hdet
  refine ⟨hx,hz,s₁,hs₁,s₂,hs₂,U₁',V₂,W₂,hU₁'o,hV₂o,hW₂o,hxU₁',hzV₂,
    fun w hw => hU₁B hw.1,hV₂B,hpair_xz,hpair_xz ▸ hp₂ ▸ hp₂W,
    fun w hw => ⟨hreg_U₁' w hw,by
      have he := hΦ_eq_U₁ hw.1
      rw [he]; exact hw.2.2⟩,
    hV₂W,fun t ht => ?_⟩
  obtain ⟨ht_f,_,ht_x,ht_y⟩ := hfac₁ t ht
  obtain ⟨fs,hfs_ana,hfs_y,hfs_z⟩ := hfac₂ t ht
  refine ⟨fs,hfs_ana,fun w hw => ?_,hfs_z⟩
  obtain ⟨y',⟨hy'V₁,hy'U₂⟩,hy'eq⟩ := hw.2.1.2
  have h1 : u t w = ht_f (pair (u t₁) (u t₂) w) := ht_x hw.1
  have h2 : ht_f (pair (u t₁) (u t₂) y') = u t y' := (ht_y hy'V₁).symm
  have h3 : u t y' = fs (pair (u s₁) (u s₂) y') := hfs_y hy'U₂
  have h4 : pair (u s₁) (u s₂) y' = Φ (pair (u t₁) (u t₂) y') := hΦ_eq_V₁ hy'V₁
  have h5 : Φ (pair (u t₁) (u t₂) w) = pair (u s₁) (u s₂) w := (hΦ_eq_U₁ hw.1).symm
  rw [h1,← hy'eq,h2,h3,h4,hy'eq,h5]; rfl

/-- `E_rel` is an equivalence relation on `B`. -/
def ERelSetoid (h : System B I a b u) : Setoid B where
  r x y := ERel u I B x.val y.val
  iseqv := ⟨fun x => ERel.refl h x.property,fun hxy => ERel.symm hxy,
    fun hxy hyz => ERel.trans h hxy hyz⟩

/-- Local plaque transport for `E_rel`: every `(x, y) ∈ E_rel` extends
to a real-analytic map `σ` near `x` with `σ x = y` and `(x', σ x') ∈ E_rel`
for all `x'` in an open neighbourhood of `x`. -/
lemma ERel.plaque (h : System B I a b u) {x y : Point} (hxy : ERel u I B x y) :
    ∃ σ : Point → Point, AnalyticAt ℝ σ x ∧ σ x = y ∧
      ∀ᶠ x' in 𝓝 x, ERel u I B x' (σ x') := by
  obtain ⟨hx,hy,t₁,ht₁,t₂,ht₂,U,V,W,hUo,hVo,hWo,hxU,hyV,hUB,hVB,hp,hpW,hUW,hVW,hfac⟩ := hxy
  obtain ⟨τ,hτ,hτy,hτr⟩ := analytic_pair_section
    (h.analytic t₁ ht₁ y hy) (h.analytic t₂ ht₂ y hy) (hVW y hyV).1
  let σ : Point → Point := τ ∘ pair (u t₁) (u t₂)
  have hσ_ana : AnalyticAt ℝ σ x :=
    AnalyticAt.comp (g := τ) (f := pair (u t₁) (u t₂))
      (by rwa [hp]) (pair_ana_pt (h.analytic t₁ ht₁ x hx) (h.analytic t₂ ht₂ x hx))
  have hσx : σ x = y := by simp [σ,hp,hτy]
  have hpc := pair_continuous (h.analytic t₁ ht₁ x hx).continuousAt
    (h.analytic t₂ ht₂ x hx).continuousAt
  refine ⟨σ,hσ_ana,hσx,?_⟩
  filter_upwards [hUo.mem_nhds hxU,
    hσ_ana.continuousAt.eventually (by rw [hσx]; exact hVo.mem_nhds hyV),
    hpc.eventually (by rwa [hp] : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) x),
      (pair (u t₁) (u t₂) ∘ τ) q = id q)] with z hzU hσV hzpair
  exact ⟨hUB hzU,hVB hσV,t₁,ht₁,t₂,ht₂,U,V,W,hUo,hVo,hWo,hzU,hσV,hUB,hVB,
    hzpair.symm,(hUW z hzU).2,hUW,hVW,hfac⟩

/-- An allowed selection `H ⊆ E_rel` (`thm:surfaces(1)`): an equivalence
relation on `B` contained in `E_rel` that is clopen inside `E_rel`. -/
structure IsAllowed (h : System B I a b u) (H : Point → Point → Prop) : Prop where
  sub : ∀ x y, H x y → ERel u I B x y
  refl : ∀ x ∈ B, H x x
  symm : ∀ x y, H x y → H y x
  trans : ∀ x y z, H x y → H y z → H x z
  isOpen : ∀ x y, H x y → ∀ᶠ p : Point × Point in 𝓝 (x,y),
    ERel u I B p.1 p.2 → H p.1 p.2
  isClosed_rel : ∀ x y, ERel u I B x y → ¬ H x y →
    ∀ᶠ p : Point × Point in 𝓝 (x,y), ERel u I B p.1 p.2 → ¬ H p.1 p.2

/-- Every allowed selection `H ⊆ E_rel` automatically satisfies
`PlaqueTransport H B`, discharging the hypothesis of
`Snapshot.line_class_generic_iff`. -/
theorem IsAllowed.plaqueTransport {h : System B I a b u} {H : Point → Point → Prop}
    (hA : IsAllowed h H) : PlaqueTransport H B := by
  intro x hx y hy
  obtain ⟨σ,hσ,hσx,hσE⟩ := ERel.plaque h (hA.sub x y hy.2)
  have hprod : ContinuousAt (fun z : Point => (z,σ z)) x :=
    continuousAt_id.prodMk hσ.continuousAt
  refine ⟨σ,hσx,hσ.continuousAt,?_⟩
  filter_upwards [hσE,hprod.eventually (by dsimp only; rw [hσx]; exact hA.isOpen x y hy.2)] with z hzE hzH
  exact ⟨hzE.2.1,hzH hzE⟩

/-- Generic `m_arc = 2` corollary of `thm:surfaces(3)` for any allowed
selection `H ⊆ E_rel`, with `PlaqueTransport` discharged by `E_rel`. -/
theorem line_class_allowed_iff (h : System B I a b u) {H : Point → Point → Prop}
    (hA : IsAllowed h H) (hr : ∀ x ∈ B, RegularArc a b B x)
    (hle : ∀ x ∈ B, arcRank a b B x ≤ 2)
    (hgen : Generic B (fun x => arcRank a b B x = 2))
    (hlo : ∀ x ∈ B, arc a b B x ⊆ classOf H B x)
    (hhi : ∀ x ∈ B, classOf H B x ⊆ fibre a b B x) :
    (∀ x ∈ B, rankOn a b (classOf H B x) ≤ 2) ↔
      ∀ x ∈ B, ∀ y ∈ classOf H B x, ELine a b B x y :=
  line_class_generic_iff h.toChart hr hle hgen hlo hhi hA.plaqueTransport

/-- Quotient map by any plaque-transported equivalence relation on `B`
is an open map. -/
lemma isOpenMap_quotient_of_plaque {R : Setoid B}
    (hpl : ∀ x y : B, R.r x y →
      ∃ σ : Point → Point, σ x.val = y.val ∧ ContinuousAt σ x.val ∧
        ∀ᶠ z in 𝓝 x.val, ∃ hz : z ∈ B, ∃ hσz : σ z ∈ B, R.r ⟨z,hz⟩ ⟨σ z,hσz⟩) :
    IsOpenMap (Quotient.mk R) := by
  intro U hU
  rw [isOpen_coinduced]
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y,hyU,hxy⟩
  obtain ⟨σ,hσx,hσc,hσr⟩ := hpl x y (Quotient.exact hxy.symm)
  have hU_open : ∃ W : Set Point, IsOpen W ∧ W ∩ B = Subtype.val '' U := by
    obtain ⟨W,hWo,hWeq⟩ := isOpen_induced_iff.mp hU
    refine ⟨W,hWo,?_⟩
    ext z; constructor
    · rintro ⟨hzW,hzB⟩; exact ⟨⟨z,hzB⟩,by rwa [← hWeq],rfl⟩
    · rintro ⟨⟨z,hzB⟩,hzU,rfl⟩; exact ⟨by rw [← hWeq] at hzU; exact hzU,hzB⟩
  obtain ⟨W,hWo,hWeq⟩ := hU_open
  have hyW : y.val ∈ W := by
    have : y.val ∈ W ∩ B := hWeq ▸ ⟨y,hyU,rfl⟩
    exact this.1
  have hσW : ∀ᶠ z in 𝓝 x.val, σ z ∈ W :=
    hσc.eventually (by rw [hσx]; exact hWo.mem_nhds hyW)
  have hev : ∀ᶠ z : B in 𝓝 x, Quotient.mk R z ∈ Quotient.mk R '' U := by
    have hpull := continuous_subtypeVal.continuousAt (x := x) |>.eventually (hσr.and hσW)
    filter_upwards [hpull] with z ⟨⟨hzB,hσB,hrel⟩,hW⟩
    have hσU : (⟨σ z.val,hσB⟩ : B) ∈ U := by
      have hm : σ z.val ∈ Subtype.val '' U := hWeq ▸ ⟨hW,hσB⟩
      obtain ⟨w,hwU,hweq⟩ := hm
      have : w = ⟨σ z.val,hσB⟩ := Subtype.ext hweq
      exact this ▸ hwU
    exact ⟨⟨σ z.val,hσB⟩,hσU,Quotient.sound (R.symm hrel)⟩
  exact hev

/-- Quotient of `B` by a closed equivalence relation with open quotient
map is Hausdorff (`thm:surfaces(1)`). -/
lemma t2Space_quotient_of_closed {R : Setoid B}
    (hopen : IsOpenMap (Quotient.mk R))
    (hclosed : IsClosed {p : B × B | R.r p.1 p.2}) :
    T2Space (Quotient R) := by
  rw [t2_iff_isClosed_diagonal]
  rw [← isOpen_compl_iff]
  have heq : (Set.diagonal (Quotient R))ᶜ =
      Prod.map (Quotient.mk R) (Quotient.mk R) '' ({p : B × B | R.r p.1 p.2})ᶜ := by
    ext ⟨q₁,q₂⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y,rfl⟩ := Quotient.exists_rep q₂
    constructor
    · intro hne; exact ⟨(x,y),fun hr => hne (Quotient.sound hr),rfl⟩
    · rintro ⟨⟨x',y'⟩,hnr,he⟩ hdiag
      have h1 : Quotient.mk R x' = Quotient.mk R x := congrArg Prod.fst he
      have h2 : Quotient.mk R y' = Quotient.mk R y := congrArg Prod.snd he
      exact hnr (R.trans (Quotient.exact h1) (R.trans (Quotient.exact hdiag) (R.symm (Quotient.exact h2))))
  rw [heq]
  exact (hopen.prodMap hopen) _ hclosed.isOpen_compl

/-- The full-fibre relation `H_q = {(x, y) ∈ B × B | (a, b)(x) = (a, b)(y)}`. -/
def Hq (a b : Scalar) (B : Set Point) (x y : Point) : Prop :=
  x ∈ B ∧ y ∈ B ∧ pair a b x = pair a b y

/-- Setoid of `H_q` on `B`. -/
def HqSetoid (a b : Scalar) (B : Set Point) : Setoid B where
  r x y := pair a b x.val = pair a b y.val
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h1 h2 => h1.trans h2⟩

/-- `M_{H_q} = B / H_q` is homeomorphic to the open set `q(B) ⊆ Labels`
(`thm:surfaces(1)`). -/
def hqHomeomorph (h : Chart B a b) :
    Quotient (HqSetoid a b B) ≃ₜ (pair a b '' B) := by
  let f : B → pair a b '' B := fun x => ⟨pair a b x.val,⟨x.val,x.property,rfl⟩⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_iff_continuousAt.mpr fun x =>
        (h.left x.val x.property).continuousAt.comp continuous_subtypeVal.continuousAt
    · exact continuous_iff_continuousAt.mpr fun x =>
        (h.right x.val x.property).continuousAt.comp continuous_subtypeVal.continuousAt
  let g : Quotient (HqSetoid a b B) → pair a b '' B :=
    Quotient.lift f fun _ _ hxy => Subtype.ext hxy
  have hg_cont : Continuous g := hf_cont.quotient_lift _
  have hg_bij : Function.Bijective g := by
    constructor
    · intro q₁ q₂ heq
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨y,rfl⟩ := Quotient.exists_rep q₂
      exact Quotient.sound (congrArg Subtype.val heq)
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨Quotient.mk _ ⟨x,hx⟩,rfl⟩
  have hg_open : IsOpenMap g := by
    intro U hU
    rw [isOpen_coinduced] at hU
    obtain ⟨W,hWo,hWeq⟩ := isOpen_induced_iff.mp hU
    have him : Subtype.val '' (g '' U) = pair a b '' (W ∩ B) := by
      ext v; constructor
      · rintro ⟨_,⟨q,hqU,rfl⟩,rfl⟩
        obtain ⟨x,rfl⟩ := Quotient.exists_rep q
        have hxW : x.val ∈ W := by
          change x ∈ (Subtype.val : B → Point) ⁻¹' W; rw [hWeq]; exact hqU
        exact ⟨x.val,⟨hxW,x.property⟩,rfl⟩
      · rintro ⟨x,⟨hxW,hxB⟩,rfl⟩
        refine ⟨f ⟨x,hxB⟩,⟨Quotient.mk _ ⟨x,hxB⟩,?_,rfl⟩,rfl⟩
        change (⟨x,hxB⟩ : B) ∈ @Quotient.mk' B (HqSetoid a b B) ⁻¹' U
        rw [← hWeq]; exact hxW
    rw [isOpen_induced_iff]
    exact ⟨pair a b '' (W ∩ B),h.pair_open_map (hWo.inter h.dom) inter_subset_right,
      by ext ⟨v,hv⟩; simp only [mem_preimage]; constructor
         · intro hv'
           have : v ∈ Subtype.val '' (g '' U) := him.symm ▸ hv'
           obtain ⟨w,hw,hwe⟩ := this
           have : w = ⟨v,hv⟩ := Subtype.ext hwe
           exact this ▸ hw
         · intro hw; exact him ▸ ⟨⟨v,hv⟩,hw,rfl⟩⟩
  exact Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective g hg_bij) hg_cont hg_open

/-- Any nonempty open subset of `Labels = Fin 2 → ℝ` is noncompact. -/
lemma noncompact_of_open_nonempty {S : Set Labels} (hS : IsOpen S) (hne : S.Nonempty) :
    ¬ CompactSpace S := by
  intro hc
  have hcomp : IsCompact S := isCompact_iff_compactSpace.mpr hc
  have hclopen : IsClopen S := ⟨hcomp.isClosed,hS⟩
  rcases isClopen_iff.mp hclopen with he | hu
  · exact hne.ne_empty he
  · rw [hu] at hcomp
    have hb := hcomp.isBounded
    obtain ⟨R,hR⟩ := hb.subset_closedBall (0 : Labels)
    let v : Labels := ![max R 0 + 1, 0]
    have hv := hR (mem_univ v)
    rw [Metric.mem_closedBall,dist_zero_right] at hv
    have h0 := (norm_le_pi_norm v 0).trans hv
    have : max R 0 + 1 ≤ R := by
      simpa [v,Real.norm_eq_abs,abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)] using h0
    linarith [le_max_left R 0]

/-- Noncompactness of `M_H = B / H` for any equivalence relation `H ⊆ H_q`
on nonempty `B` (`thm:surfaces(2)`, in particular for `M_0 = B / H_0`). -/
theorem quotient_noncompact_of_sub_Hq (h : Chart B a b) (hne : B.Nonempty)
    {R : Setoid B} (hsub : ∀ x y : B, R.r x y → pair a b x.val = pair a b y.val) :
    ¬ CompactSpace (Quotient R) := by
  intro hc
  let φ : Quotient R → Quotient (HqSetoid a b B) :=
    Quotient.lift (Quotient.mk (HqSetoid a b B)) fun x y hxy => Quotient.sound (hsub x y hxy)
  have hφ_cont : Continuous φ := continuous_quotient_mk'.quotient_lift _
  have hφ_surj : Function.Surjective φ := fun q => by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk R x,rfl⟩
  have he_surj : Function.Surjective ((hqHomeomorph h) ∘ φ) :=
    (hqHomeomorph h).surjective.comp hφ_surj
  have hcomp_img : CompactSpace (pair a b '' B) :=
    ⟨by
      rw [← Set.image_univ_of_surjective he_surj]
      exact isCompact_univ.image ((hqHomeomorph h).continuous.comp hφ_cont)⟩
  exact noncompact_of_open_nonempty (h.pair_open_map h.dom Subset.rfl) (hne.image _) hcomp_img

/-- Connectedness and second-countability of `M_H = B / H` for any
open-quotient equivalence relation on connected `B`. -/
theorem quotient_topology_properties (hc : IsPreconnected B) (hne : B.Nonempty)
    {R : Setoid B} (hopen : IsOpenMap (Quotient.mk R))
    (hclosed : IsClosed {p : B × B | R.r p.1 p.2}) :
    T2Space (Quotient R) ∧ ConnectedSpace (Quotient R) ∧
      SecondCountableTopology (Quotient R) := by
  have : Nonempty B := hne.to_subtype
  have : ConnectedSpace B := isConnected_iff_connectedSpace.mp ⟨hne,hc⟩
  refine ⟨t2Space_quotient_of_closed hopen hclosed,
    (Quotient.mk_surjective.connectedSpace continuous_quotient_mk'),?_⟩
  obtain ⟨s,hs_count,_,hs_basis⟩ := TopologicalSpace.exists_countable_basis B
  have hbas : TopologicalSpace.IsTopologicalBasis ((fun U => Quotient.mk R '' U) '' s) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U,hU,rfl⟩; exact hopen U (hs_basis.isOpen hU)
    · intro q V hqV hVo
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      have hpre := continuous_quotient_mk'.isOpen_preimage V hVo |>.mem_nhds hqV
      obtain ⟨U,hUs,hxU,hUV⟩ := hs_basis.mem_nhds_iff.mp hpre
      refine ⟨Quotient.mk R '' U,⟨U,hUs,rfl⟩,⟨x,hxU,rfl⟩,?_⟩
      rintro _ ⟨y,hyU,rfl⟩; exact hUV hyU
  exact ⟨⟨_,hs_count.image _,hbas.eq_generateFrom⟩⟩

end Snapshot
end Heat.Flows