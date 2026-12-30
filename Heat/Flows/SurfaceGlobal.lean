module

public import Heat.Flows.SurfaceEtale
public import Heat.Flows.Descent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology ContDiff

namespace Snapshot
open Heat.Helmholtz Quadratic

variable {B : Set Point} {I D : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

private lemma pair_ana_g {f g : Scalar} {x : Point}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (pair f g) x :=
  (contDiffAt_pi.mpr fun i => by
    fin_cases i
    · exact hf.contDiffAt (n := ω)
    · exact hg.contDiffAt (n := ω)).analyticAt

private lemma det_factor_g {f₁ f₂ g₁ g₂ : Scalar} {Φ : Labels → Labels} {x : Point}
    (h1 : DifferentiableAt ℝ f₁ x) (h2 : DifferentiableAt ℝ f₂ x)
    (hΦ : DifferentiableAt ℝ Φ (pair f₁ f₂ x))
    (heq : pair g₁ g₂ =ᶠ[𝓝 x] Φ ∘ pair f₁ f₂)
    (hr : regular g₁ g₂ x) :
    fderiv ℝ Φ (pair f₁ f₂ x) e₁ 0 * fderiv ℝ Φ (pair f₁ f₂ x) e₂ 1 -
      fderiv ℝ Φ (pair f₁ f₂ x) e₁ 1 * fderiv ℝ Φ (pair f₁ f₂ x) e₂ 0 ≠ 0 := by
  have hg1 : g₁ =ᶠ[𝓝 x] (fun q => Φ q 0) ∘ pair f₁ f₂ := heq.mono fun _ hz => congrFun hz 0
  have hg2 : g₂ =ᶠ[𝓝 x] (fun q => Φ q 1) ∘ pair f₁ f₂ := heq.mono fun _ hz => congrFun hz 1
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

private lemma regular_factor_g {f₁ f₂ g₁ g₂ : Scalar} {Φ : Labels → Labels} {x : Point}
    (h1 : DifferentiableAt ℝ f₁ x) (h2 : DifferentiableAt ℝ f₂ x)
    (hΦ : DifferentiableAt ℝ Φ (pair f₁ f₂ x))
    (heq : pair g₁ g₂ =ᶠ[𝓝 x] Φ ∘ pair f₁ f₂)
    (hr : regular f₁ f₂ x)
    (hdet : fderiv ℝ Φ (pair f₁ f₂ x) e₁ 0 * fderiv ℝ Φ (pair f₁ f₂ x) e₂ 1 -
      fderiv ℝ Φ (pair f₁ f₂ x) e₁ 1 * fderiv ℝ Φ (pair f₁ f₂ x) e₂ 0 ≠ 0) :
    regular g₁ g₂ x := by
  have hg1 : g₁ =ᶠ[𝓝 x] (fun q => Φ q 0) ∘ pair f₁ f₂ := heq.mono fun _ hz => congrFun hz 0
  have hg2 : g₂ =ᶠ[𝓝 x] (fun q => Φ q 1) ∘ pair f₁ f₂ := heq.mono fun _ hz => congrFun hz 1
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

private lemma det_comp_eq_one {Φ Ψ : Labels → Labels} {p : Labels}
    (hΦ : DifferentiableAt ℝ Φ p) (hΨ : DifferentiableAt ℝ Ψ (Φ p))
    (hid : Ψ ∘ Φ =ᶠ[𝓝 p] id) :
    fderiv ℝ Φ p e₁ 0 * fderiv ℝ Φ p e₂ 1 -
      fderiv ℝ Φ p e₁ 1 * fderiv ℝ Φ p e₂ 0 ≠ 0 := by
  intro hz
  have hchain : (fderiv ℝ Ψ (Φ p)).comp (fderiv ℝ Φ p) = ContinuousLinearMap.id ℝ Labels := by
    have h1 := (hΨ.hasFDerivAt.comp p hΦ.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (Ψ ∘ Φ) p = fderiv ℝ id p := Filter.EventuallyEq.fderiv_eq hid
    rw [h1,fderiv_id] at h2; exact h2
  set L := fderiv ℝ Φ p
  let v : Labels := ![L e₂ 1, -L e₁ 1]
  by_cases hv : v = 0
  · have h1 : L e₂ 1 = 0 := congrFun hv 0
    have h2 : L e₁ 1 = 0 := neg_eq_zero.mp (congrFun hv 1)
    let w : Labels := ![L e₂ 0, -L e₁ 0]
    have hLw : L w = 0 := by
      have hw : w = w 0 • e₁ + w 1 • e₂ := labels_decomp w
      rw [hw,map_add,map_smul,map_smul]
      funext i; fin_cases i
      · simp [w]; ring
      · simp [w,h1,h2]
    have hw_eq : w = 0 := by
      have := congrArg (fun M : Labels →L[ℝ] Labels => M w) hchain
      simpa [L,hLw] using this.symm
    have h3 : L e₂ 0 = 0 := congrFun hw_eq 0
    have h4 : L e₁ 0 = 0 := neg_eq_zero.mp (congrFun hw_eq 1)
    have he1 : e₁ = 0 := by
      have := congrArg (fun M : Labels →L[ℝ] Labels => M e₁) hchain
      have hLe1 : L e₁ = 0 := by funext i; fin_cases i <;> assumption
      simpa [L,hLe1] using this.symm
    exact one_ne_zero (congrFun he1 0)
  · have hLv : L v = 0 := by
      have hvd : v = v 0 • e₁ + v 1 • e₂ := labels_decomp v
      rw [hvd,map_add,map_smul,map_smul]
      funext i; fin_cases i
      · simp [v]; linarith
      · simp [v]; ring
    have hv_eq : v = 0 := by
      have := congrArg (fun M : Labels →L[ℝ] Labels => M v) hchain
      simpa [L,hLv] using this.symm
    exact hv hv_eq

/-- Independence of regular snapshot pair (`thm:surfaces(1)`): if
`(x, y) ∈ E_rel` and `(u s₁, u s₂)` is any snapshot pair regular at `x`,
then `(u s₁, u s₂)` is also regular at `y`, takes the same value at `x`
and `y`, and witnesses `(x, y) ∈ E_rel` on common open neighbourhoods. -/
theorem ERel.switch_pair (h : System B I a b u) {x y : Point}
    (hxy : ERel u I B x y) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I)
    (hrx : regular (u s₁) (u s₂) x) :
    regular (u s₁) (u s₂) y ∧ pair (u s₁) (u s₂) x = pair (u s₁) (u s₂) y ∧
    ∃ (U V : Set Point) (W : Set Labels),
      IsOpen U ∧ IsOpen V ∧ IsOpen W ∧
      x ∈ U ∧ y ∈ V ∧ U ⊆ B ∧ V ⊆ B ∧
      pair (u s₁) (u s₂) x ∈ W ∧
      (∀ z ∈ U, regular (u s₁) (u s₂) z ∧ pair (u s₁) (u s₂) z ∈ W) ∧
      (∀ z ∈ V, regular (u s₁) (u s₂) z ∧ pair (u s₁) (u s₂) z ∈ W) ∧
      ∀ t ∈ I, ∃ f : Labels → ℝ, AnalyticOnNhd ℝ f W ∧
        EqOn (u t) (f ∘ pair (u s₁) (u s₂)) U ∧
        EqOn (u t) (f ∘ pair (u s₁) (u s₂)) V := by
  obtain ⟨hx,hy,t₁,ht₁,t₂,ht₂,U,V,W,hUo,hVo,hWo,hxU,hyV,hUB,hVB,hp,hpW,hUW,hVW,hfac⟩ := hxy
  obtain ⟨g₁,hg₁_ana,hg₁x,hg₁y⟩ := hfac s₁ hs₁
  obtain ⟨g₂,hg₂_ana,hg₂x,hg₂y⟩ := hfac s₂ hs₂
  let Φ : Labels → Labels := fun q => ![g₁ q, g₂ q]
  have hΦ_ana : AnalyticOnNhd ℝ Φ W := fun q hq =>
    (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (hg₁_ana q hq).contDiffAt (n := ω)
      · exact (hg₂_ana q hq).contDiffAt (n := ω)).analyticAt
  have hΦ_U : EqOn (pair (u s₁) (u s₂)) (Φ ∘ pair (u t₁) (u t₂)) U := fun w hw => by
    funext i; fin_cases i
    · exact hg₁x hw
    · exact hg₂x hw
  have hΦ_V : EqOn (pair (u s₁) (u s₂)) (Φ ∘ pair (u t₁) (u t₂)) V := fun w hw => by
    funext i; fin_cases i
    · exact hg₁y hw
    · exact hg₂y hw
  have hp_eq : pair (u s₁) (u s₂) x = pair (u s₁) (u s₂) y := by
    rw [hΦ_U hxU,hΦ_V hyV,Function.comp_apply,Function.comp_apply,hp]
  have hdet := det_factor_g (h.analytic t₁ ht₁ x hx).differentiableAt
    (h.analytic t₂ ht₂ x hx).differentiableAt (hΦ_ana _ hpW).differentiableAt
    (hΦ_U.eventuallyEq_of_mem (hUo.mem_nhds hxU)) hrx
  have hry : regular (u s₁) (u s₂) y :=
    regular_factor_g (h.analytic t₁ ht₁ y hy).differentiableAt
      (h.analytic t₂ ht₂ y hy).differentiableAt (hΦ_ana _ (hp ▸ hpW)).differentiableAt
      (hΦ_V.eventuallyEq_of_mem (hVo.mem_nhds hyV)) (hVW y hyV).1 (hp ▸ hdet)
  obtain ⟨Ψ,hΨ_ana,hΨ0,hΨL,hΨR⟩ := Moving.Spatial.Parabolic.label_inverse (hΦ_ana _ hpW) hdet
  have hΦp : Φ (pair (u t₁) (u t₂) x) = pair (u s₁) (u s₂) x := (hΦ_U hxU).symm
  have hgoodW' : ∀ᶠ q in 𝓝 (pair (u s₁) (u s₂) x),
      AnalyticAt ℝ Ψ q ∧ Ψ q ∈ W ∧ (Φ ∘ Ψ) q = q :=
    (hΦp ▸ hΨ_ana).eventually_analyticAt.and
      (((hΦp ▸ hΨ_ana).continuousAt.eventually (by rw [← hΦp,hΨ0]; exact hWo.mem_nhds hpW)).and
        (hΦp ▸ hΨR))
  obtain ⟨W',hW'sub,hW'o,hqW'⟩ := mem_nhds_iff.mp hgoodW'
  have hgoodW₀ : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) x),
      q ∈ W ∧ Φ q ∈ W' ∧ (Ψ ∘ Φ) q = q ∧
      fderiv ℝ Φ q e₁ 0 * fderiv ℝ Φ q e₂ 1 - fderiv ℝ Φ q e₁ 1 * fderiv ℝ Φ q e₂ 0 ≠ 0 := by
    have hdet_cont : ContinuousAt (fun q : Labels =>
        fderiv ℝ Φ q e₁ 0 * fderiv ℝ Φ q e₂ 1 - fderiv ℝ Φ q e₁ 1 * fderiv ℝ Φ q e₂ 0)
        (pair (u t₁) (u t₂) x) := by
      have hc (v : Labels) (i : Fin 2) : ContinuousAt (fun q : Labels => fderiv ℝ Φ q v i)
          (pair (u t₁) (u t₂) x) :=
        (((hΦ_ana _ hpW).contDiffAt (n := ω)).fderiv_right (m := ω) (by simp) |>.clm_apply
          contDiffAt_const).continuousAt |> (continuous_apply i).continuousAt.comp
      exact ((hc e₁ 0).mul (hc e₂ 1)).sub ((hc e₁ 1).mul (hc e₂ 0))
    exact Filter.Eventually.and (hWo.mem_nhds hpW)
      (Filter.Eventually.and ((hΦ_ana _ hpW).continuousAt.preimage_mem_nhds
        (by rw [hΦp]; exact hW'o.mem_nhds hqW'))
        (Filter.Eventually.and hΨL (hdet_cont.eventually_ne hdet)))
  obtain ⟨W₀,hW₀sub,hW₀o,hpW₀⟩ := mem_nhds_iff.mp hgoodW₀
  let U' : Set Point := U ∩ pair (u t₁) (u t₂) ⁻¹' W₀
  let V' : Set Point := V ∩ pair (u t₁) (u t₂) ⁻¹' W₀
  have hU'o : IsOpen U' := isOpen_iff_mem_nhds.mpr fun w hw =>
    Filter.inter_mem (hUo.mem_nhds hw.1)
      ((pair_continuous (h.analytic t₁ ht₁ w (hUB hw.1)).continuousAt
        (h.analytic t₂ ht₂ w (hUB hw.1)).continuousAt).preimage_mem_nhds (hW₀o.mem_nhds hw.2))
  have hV'o : IsOpen V' := isOpen_iff_mem_nhds.mpr fun w hw =>
    Filter.inter_mem (hVo.mem_nhds hw.1)
      ((pair_continuous (h.analytic t₁ ht₁ w (hVB hw.1)).continuousAt
        (h.analytic t₂ ht₂ w (hVB hw.1)).continuousAt).preimage_mem_nhds (hW₀o.mem_nhds hw.2))
  refine ⟨hry,hp_eq,U',V',W',hU'o,hV'o,hW'o,⟨hxU,hpW₀⟩,
    ⟨hyV,by change pair (u t₁) (u t₂) y ∈ W₀; rw [← hp]; exact hpW₀⟩,
    fun w hw => hUB hw.1,fun w hw => hVB hw.1,hqW',
    fun w hw => ⟨regular_factor_g (h.analytic t₁ ht₁ w (hUB hw.1)).differentiableAt
        (h.analytic t₂ ht₂ w (hUB hw.1)).differentiableAt
        (hΦ_ana _ (hW₀sub hw.2).1).differentiableAt
        (hΦ_U.eventuallyEq_of_mem (hUo.mem_nhds hw.1)) (hUW w hw.1).1 (hW₀sub hw.2).2.2.2,
      by rw [hΦ_U hw.1]; exact (hW₀sub hw.2).2.1⟩,
    fun w hw => ⟨regular_factor_g (h.analytic t₁ ht₁ w (hVB hw.1)).differentiableAt
        (h.analytic t₂ ht₂ w (hVB hw.1)).differentiableAt
        (hΦ_ana _ (hW₀sub hw.2).1).differentiableAt
        (hΦ_V.eventuallyEq_of_mem (hVo.mem_nhds hw.1)) (hVW w hw.1).1 (hW₀sub hw.2).2.2.2,
      by rw [hΦ_V hw.1]; exact (hW₀sub hw.2).2.1⟩,
    fun t ht => ?_⟩
  obtain ⟨ft,hft_ana,hft_x,hft_y⟩ := hfac t ht
  refine ⟨ft ∘ Ψ,fun q hq => AnalyticAt.comp (g := ft) (f := Ψ)
      (hft_ana _ (hW'sub hq).2.1) (hW'sub hq).1,
    fun w hw => by
      change u t w = ft (Ψ (pair (u s₁) (u s₂) w))
      rw [hΦ_U hw.1,Function.comp_apply,show Ψ (Φ (pair (u t₁) (u t₂) w)) = pair (u t₁) (u t₂) w
        from (hW₀sub hw.2).2.2.1]
      exact hft_x hw.1,
    fun w hw => by
      change u t w = ft (Ψ (pair (u s₁) (u s₂) w))
      rw [hΦ_V hw.1,Function.comp_apply,show Ψ (Φ (pair (u t₁) (u t₂) w)) = pair (u t₁) (u t₂) w
        from (hW₀sub hw.2).2.2.1]
      exact hft_y hw.1⟩

/-- Closedness of `E_rel` inside `B × B` (`thm:surfaces(1)`): real
analyticity of the snapshots forces any limit point `(x, y) ∈ B × B` of
`E_rel` to lie in `E_rel`. -/
theorem ERel.isClosed (h : System B I a b u) :
    IsClosed {p : B × B | ERel u I B p.1.val p.2.val} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ hnot
  by_contra hnot_nhds
  obtain ⟨t₁,ht₁,t₂,ht₂,Ux,Wx,hUxo,hWxo,hxUx,hUxB,hpWx,hUxW,hfacx⟩ := h.local_factor hx
  obtain ⟨s₁,hs₁,s₂,hs₂,Vy,Wy,hVyo,hWyo,hyVy,hVyB,hqWy,hVyW,hfacy⟩ := h.local_factor hy
  obtain ⟨g₁,hg₁_ana,hg₁x⟩ := hfacx s₁ hs₁
  obtain ⟨g₂,hg₂_ana,hg₂x⟩ := hfacx s₂ hs₂
  obtain ⟨k₁,hk₁_ana,hk₁y⟩ := hfacy t₁ ht₁
  obtain ⟨k₂,hk₂_ana,hk₂y⟩ := hfacy t₂ ht₂
  let Φ : Labels → Labels := fun q => ![g₁ q, g₂ q]
  let Ψ : Labels → Labels := fun q => ![k₁ q, k₂ q]
  have hΦ_ana : AnalyticOnNhd ℝ Φ Wx := fun q hq =>
    (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (hg₁_ana q hq).contDiffAt (n := ω)
      · exact (hg₂_ana q hq).contDiffAt (n := ω)).analyticAt
  have hΨ_ana : AnalyticOnNhd ℝ Ψ Wy := fun q hq =>
    (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (hk₁_ana q hq).contDiffAt (n := ω)
      · exact (hk₂_ana q hq).contDiffAt (n := ω)).analyticAt
  have hΦ_eq : EqOn (pair (u s₁) (u s₂)) (Φ ∘ pair (u t₁) (u t₂)) Ux := fun w hw => by
    funext i; fin_cases i
    · exact hg₁x hw
    · exact hg₂x hw
  have hΨ_eq : EqOn (pair (u t₁) (u t₂)) (Ψ ∘ pair (u s₁) (u s₂)) Vy := fun w hw => by
    funext i; fin_cases i
    · exact hk₁y hw
    · exact hk₂y hw
  have hcx := pair_continuous (h.analytic t₁ ht₁ x hx).continuousAt
    (h.analytic t₂ ht₂ x hx).continuousAt
  have hcy := pair_continuous (h.analytic s₁ hs₁ y hy).continuousAt
    (h.analytic s₂ hs₂ y hy).continuousAt
  obtain ⟨δx,hδx,hbx⟩ := Metric.isOpen_iff.mp hWxo _ hpWx
  obtain ⟨δy,hδy,hby⟩ := Metric.isOpen_iff.mp hWyo _ hqWy
  let Bx := Metric.ball (pair (u t₁) (u t₂) x) δx
  let By := Metric.ball (pair (u s₁) (u s₂) y) δy
  let Ux' : Set Point := Ux ∩ pair (u t₁) (u t₂) ⁻¹' Bx
  let Vy' : Set Point := Vy ∩ pair (u s₁) (u s₂) ⁻¹' By
  have hUx'o : IsOpen Ux' := isOpen_iff_mem_nhds.mpr fun w hw =>
    Filter.inter_mem (hUxo.mem_nhds hw.1)
      ((pair_continuous (h.analytic t₁ ht₁ w (hUxB hw.1)).continuousAt
        (h.analytic t₂ ht₂ w (hUxB hw.1)).continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds hw.2))
  have hVy'o : IsOpen Vy' := isOpen_iff_mem_nhds.mpr fun w hw =>
    Filter.inter_mem (hVyo.mem_nhds hw.1)
      ((pair_continuous (h.analytic s₁ hs₁ w (hVyB hw.1)).continuousAt
        (h.analytic s₂ hs₂ w (hVyB hw.1)).continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds hw.2))
  have hmem_nbhd : {p : B × B | p.1.val ∈ Ux' ∧ p.2.val ∈ Vy'} ∈ 𝓝 ((⟨x,hx⟩,⟨y,hy⟩) : B × B) := by
    have ho : IsOpen {p : B × B | p.1.val ∈ Ux' ∧ p.2.val ∈ Vy'} :=
      (continuous_subtypeVal.comp continuous_fst |>.isOpen_preimage Ux' hUx'o).inter
        (continuous_subtypeVal.comp continuous_snd |>.isOpen_preimage Vy' hVy'o)
    exact ho.mem_nhds ⟨⟨hxUx,Metric.mem_ball_self hδx⟩,⟨hyVy,Metric.mem_ball_self hδy⟩⟩
  have hclos : ∃ p ∈ {p : B × B | p.1.val ∈ Ux' ∧ p.2.val ∈ Vy'},
      ERel u I B p.1.val p.2.val := by
    by_contra! hh
    exact hnot_nhds (Filter.mem_of_superset hmem_nbhd hh)
  have hp_eq_xy : pair (u t₁) (u t₂) x = pair (u t₁) (u t₂) y ∧
      pair (u s₁) (u s₂) x = pair (u s₁) (u s₂) y := by
    have hEq (F : Point → Point → Prop) (hF : IsClosed {p : B × B | F p.1.val p.2.val})
        (himpl : ∀ w₁ ∈ Ux', ∀ w₂ ∈ Vy', ERel u I B w₁ w₂ → F w₁ w₂) : F x y := by
      by_contra hnf
      have hnb : {p : B × B | p.1.val ∈ Ux' ∧ p.2.val ∈ Vy' ∧ ¬ F p.1.val p.2.val} ∈
          𝓝 ((⟨x,hx⟩,⟨y,hy⟩) : B × B) :=
        Filter.mem_of_superset (Filter.inter_mem hmem_nbhd (hF.isOpen_compl.mem_nhds hnf))
          fun p ⟨⟨hp1,hp2⟩,hp3⟩ => ⟨hp1,hp2,hp3⟩
      have hsub : {p : B × B | p.1.val ∈ Ux' ∧ p.2.val ∈ Vy' ∧ ¬ F p.1.val p.2.val} ⊆
          ({p : B × B | ERel u I B p.1.val p.2.val})ᶜ := fun p hp hrel =>
        hp.2.2 (himpl p.1.val hp.1 p.2.val hp.2.1 hrel)
      exact hnot_nhds (Filter.mem_of_superset hnb hsub)
    have hct : IsClosed {p : B × B | pair (u t₁) (u t₂) p.1.val = pair (u t₁) (u t₂) p.2.val} :=
      isClosed_eq
        (continuous_iff_continuousAt.mpr fun p =>
          ContinuousAt.comp (g := pair (u t₁) (u t₂)) (f := Subtype.val ∘ Prod.fst)
            (pair_continuous (h.analytic t₁ ht₁ p.1.val p.1.property).continuousAt
              (h.analytic t₂ ht₂ p.1.val p.1.property).continuousAt)
            (continuous_subtypeVal.comp continuous_fst).continuousAt)
        (continuous_iff_continuousAt.mpr fun p =>
          ContinuousAt.comp (g := pair (u t₁) (u t₂)) (f := Subtype.val ∘ Prod.snd)
            (pair_continuous (h.analytic t₁ ht₁ p.2.val p.2.property).continuousAt
              (h.analytic t₂ ht₂ p.2.val p.2.property).continuousAt)
            (continuous_subtypeVal.comp continuous_snd).continuousAt)
    have hcs : IsClosed {p : B × B | pair (u s₁) (u s₂) p.1.val = pair (u s₁) (u s₂) p.2.val} :=
      isClosed_eq
        (continuous_iff_continuousAt.mpr fun p =>
          ContinuousAt.comp (g := pair (u s₁) (u s₂)) (f := Subtype.val ∘ Prod.fst)
            (pair_continuous (h.analytic s₁ hs₁ p.1.val p.1.property).continuousAt
              (h.analytic s₂ hs₂ p.1.val p.1.property).continuousAt)
            (continuous_subtypeVal.comp continuous_fst).continuousAt)
        (continuous_iff_continuousAt.mpr fun p =>
          ContinuousAt.comp (g := pair (u s₁) (u s₂)) (f := Subtype.val ∘ Prod.snd)
            (pair_continuous (h.analytic s₁ hs₁ p.2.val p.2.property).continuousAt
              (h.analytic s₂ hs₂ p.2.val p.2.property).continuousAt)
            (continuous_subtypeVal.comp continuous_snd).continuousAt)
    exact ⟨hEq _ hct fun w₁ hw₁ _ _ hr => (hr.switch_pair h ht₁ ht₂ (hUxW w₁ hw₁.1).1).2.1,
      hEq _ hcs fun _ _ w₂ hw₂ hr => (hr.symm.switch_pair h hs₁ hs₂ (hVyW w₂ hw₂.1).1).2.1.symm⟩
  obtain ⟨⟨⟨x₀,hx₀⟩,⟨y₀,hy₀⟩⟩,⟨hx₀U,hy₀V⟩,hrel₀⟩ := hclos
  obtain ⟨hry₀,_,U₀,V₀,W₀,hU₀o,hV₀o,hW₀o,hx₀U₀,hy₀V₀,hU₀B,hV₀B,hp₀W₀,hU₀W,hV₀W,hfac₀⟩ :=
    hrel₀.switch_pair h ht₁ ht₂ (hUxW x₀ hx₀U.1).1
  have hΦ_x₀ : Φ (pair (u t₁) (u t₂) x₀) = pair (u s₁) (u s₂) x₀ := (hΦ_eq hx₀U.1).symm
  have hΨ_y₀ : Ψ (pair (u s₁) (u s₂) y₀) = pair (u t₁) (u t₂) y₀ := (hΨ_eq hy₀V.1).symm
  have hrel₀' := hrel₀.switch_pair h ht₁ ht₂ (hUxW x₀ hx₀U.1).1
  have hpair_t₀ : pair (u t₁) (u t₂) x₀ = pair (u t₁) (u t₂) y₀ := hrel₀'.2.1
  have hpair_s₀ : pair (u s₁) (u s₂) x₀ = pair (u s₁) (u s₂) y₀ :=
    (hrel₀.symm.switch_pair h hs₁ hs₂ (hVyW y₀ hy₀V.1).1).2.1.symm
  have hBx_in_Wy : ∃ rx > 0, Metric.ball (pair (u t₁) (u t₂) x) rx ⊆ Bx ∩ Φ ⁻¹' By := by
    have hΦx : Φ (pair (u t₁) (u t₂) x) = pair (u s₁) (u s₂) y := by
      have h1 : pair (u s₁) (u s₂) x = Φ (pair (u t₁) (u t₂) x) := hΦ_eq hxUx
      rw [← h1,hp_eq_xy.2]
    have ho : IsOpen (Bx ∩ Φ ⁻¹' By) := isOpen_iff_mem_nhds.mpr fun q hq =>
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hq.1)
        ((hΦ_ana q (hbx hq.1)).continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hq.2))
    exact Metric.isOpen_iff.mp ho _ ⟨Metric.mem_ball_self hδx,by change Φ _ ∈ By; rw [hΦx]; exact Metric.mem_ball_self hδy⟩
  obtain ⟨rx,hrx_pos,hrx_sub⟩ := hBx_in_Wy
  have hBy_in_Wx : ∃ ry > 0, Metric.ball (pair (u s₁) (u s₂) y) ry ⊆
      By ∩ Ψ ⁻¹' Metric.ball (pair (u t₁) (u t₂) x) rx := by
    have hΨy : Ψ (pair (u s₁) (u s₂) y) = pair (u t₁) (u t₂) x := by
      have h1 : pair (u t₁) (u t₂) y = Ψ (pair (u s₁) (u s₂) y) := hΨ_eq hyVy
      rw [← h1,hp_eq_xy.1]
    have ho : IsOpen (By ∩ Ψ ⁻¹' Metric.ball (pair (u t₁) (u t₂) x) rx) :=
      isOpen_iff_mem_nhds.mpr fun q hq =>
        Filter.inter_mem (Metric.isOpen_ball.mem_nhds hq.1)
          ((hΨ_ana q (hby hq.1)).continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hq.2))
    exact Metric.isOpen_iff.mp ho _ ⟨Metric.mem_ball_self hδy,
      by change Ψ _ ∈ Metric.ball (pair (u t₁) (u t₂) x) rx; rw [hΨy]; exact Metric.mem_ball_self hrx_pos⟩
  obtain ⟨ry,hry_pos,hry_sub⟩ := hBy_in_Wx
  have hnbhd2 : {p : B × B | p.1.val ∈ Ux' ∧ pair (u t₁) (u t₂) p.1.val ∈ Metric.ball (pair (u t₁) (u t₂) x) rx ∧
      p.2.val ∈ Vy' ∧ pair (u s₁) (u s₂) p.2.val ∈ Metric.ball (pair (u s₁) (u s₂) y) ry} ∈
      𝓝 ((⟨x,hx⟩,⟨y,hy⟩) : B × B) := by
    have ho1 : IsOpen {p : B × B | p.1.val ∈ Ux'} :=
      (continuous_subtypeVal.comp continuous_fst).isOpen_preimage Ux' hUx'o
    have ho2 : IsOpen {p : B × B | pair (u t₁) (u t₂) p.1.val ∈ Metric.ball (pair (u t₁) (u t₂) x) rx} :=
      isOpen_iff_mem_nhds.mpr fun p hp =>
        (ContinuousAt.comp (g := pair (u t₁) (u t₂)) (f := Subtype.val ∘ Prod.fst)
          (pair_continuous (h.analytic t₁ ht₁ p.1.val p.1.property).continuousAt
            (h.analytic t₂ ht₂ p.1.val p.1.property).continuousAt)
          (continuous_subtypeVal.comp continuous_fst).continuousAt).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hp)
    have ho3 : IsOpen {p : B × B | p.2.val ∈ Vy'} :=
      (continuous_subtypeVal.comp continuous_snd).isOpen_preimage Vy' hVy'o
    have ho4 : IsOpen {p : B × B | pair (u s₁) (u s₂) p.2.val ∈ Metric.ball (pair (u s₁) (u s₂) y) ry} :=
      isOpen_iff_mem_nhds.mpr fun p hp =>
        (ContinuousAt.comp (g := pair (u s₁) (u s₂)) (f := Subtype.val ∘ Prod.snd)
          (pair_continuous (h.analytic s₁ hs₁ p.2.val p.2.property).continuousAt
            (h.analytic s₂ hs₂ p.2.val p.2.property).continuousAt)
          (continuous_subtypeVal.comp continuous_snd).continuousAt).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hp)
    exact (ho1.inter (ho2.inter (ho3.inter ho4))).mem_nhds
      ⟨⟨hxUx,Metric.mem_ball_self hδx⟩,Metric.mem_ball_self hrx_pos,
       ⟨hyVy,Metric.mem_ball_self hδy⟩,Metric.mem_ball_self hry_pos⟩
  have hex2 : ∃ p ∈ {p : B × B | p.1.val ∈ Ux' ∧ pair (u t₁) (u t₂) p.1.val ∈ Metric.ball (pair (u t₁) (u t₂) x) rx ∧
      p.2.val ∈ Vy' ∧ pair (u s₁) (u s₂) p.2.val ∈ Metric.ball (pair (u s₁) (u s₂) y) ry},
      ERel u I B p.1.val p.2.val := by
    by_contra! hh; exact hnot_nhds (Filter.mem_of_superset hnbhd2 hh)
  obtain ⟨⟨⟨x₁,hx₁⟩,⟨y₁,hy₁⟩⟩,⟨hx₁U,hx₁r,hy₁V,hy₁r⟩,hrel₁⟩ := hex2
  have hrel₁t := hrel₁.switch_pair h ht₁ ht₂ (hUxW x₁ hx₁U.1).1
  have hrel₁s := hrel₁.symm.switch_pair h hs₁ hs₂ (hVyW y₁ hy₁V.1).1
  obtain ⟨Ut,Vt,Wt,hUto,hVto,hWto,hx₁Ut,hy₁Vt,hUtB,hVtB,hp₁Wt,hUtW,hVtW,hfact₁⟩ := hrel₁t.2.2
  have hOt_open : IsOpen (Ux' ∩ Ut ∩ pair (u t₁) (u t₂) ⁻¹' Metric.ball (pair (u t₁) (u t₂) x) rx) :=
    isOpen_iff_mem_nhds.mpr fun w hw =>
      Filter.inter_mem ((hUx'o.inter hUto).mem_nhds hw.1)
        ((pair_continuous (h.analytic t₁ ht₁ w (hUxB hw.1.1.1)).continuousAt
          (h.analytic t₂ ht₂ w (hUxB hw.1.1.1)).continuousAt).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hw.2))
  have hopen_t : IsOpen (pair (u t₁) (u t₂) '' (Ux' ∩ Ut ∩ pair (u t₁) (u t₂) ⁻¹' Metric.ball (pair (u t₁) (u t₂) x) rx)) :=
    Chart.pair_open_map ⟨hOt_open,
      fun w hw => (h.analytic t₁ ht₁ w (hUxB hw.1.1.1)).contDiffAt,
      fun w hw => (h.analytic t₂ ht₂ w (hUxB hw.1.1.1)).contDiffAt,
      fun w hw => (hUxW w hw.1.1.1).1⟩ hOt_open Subset.rfl
  have hΨΦ_id : ∀ q ∈ Metric.ball (pair (u t₁) (u t₂) x) rx, Ψ (Φ q) = q := by
    have hcomp_ana : AnalyticOnNhd ℝ (Ψ ∘ Φ) (Metric.ball (pair (u t₁) (u t₂) x) rx) :=
      fun q hq => AnalyticAt.comp (g := Ψ) (f := Φ)
        (hΨ_ana _ (hby (hrx_sub hq).2)) (hΦ_ana _ (hbx (hrx_sub hq).1))
    have hopen_eq : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) x₁), (Ψ ∘ Φ) q = id q := by
      have hV₀_open : IsOpen (pair (u t₁) (u t₂) '' (Vy' ∩ Vt)) :=
        Chart.pair_open_map ⟨hVy'o.inter hVto,
          fun w hw => (h.analytic t₁ ht₁ w (hVtB hw.2)).contDiffAt,
          fun w hw => (h.analytic t₂ ht₂ w (hVtB hw.2)).contDiffAt,
          fun w hw => (hVtW w hw.2).1⟩ (hVy'o.inter hVto) Subset.rfl
      have hmemO : pair (u t₁) (u t₂) x₁ ∈
          pair (u t₁) (u t₂) '' (Ux' ∩ Ut ∩ pair (u t₁) (u t₂) ⁻¹' Metric.ball (pair (u t₁) (u t₂) x) rx) ∩
          pair (u t₁) (u t₂) '' (Vy' ∩ Vt) :=
        ⟨⟨x₁,⟨⟨hx₁U,hx₁Ut⟩,hx₁r⟩,rfl⟩,⟨y₁,⟨hy₁V,hy₁Vt⟩,hrel₁t.2.1.symm⟩⟩
      have hO_open : IsOpen (pair (u t₁) (u t₂) '' (Ux' ∩ Ut ∩ pair (u t₁) (u t₂) ⁻¹' Metric.ball (pair (u t₁) (u t₂) x) rx) ∩
          pair (u t₁) (u t₂) '' (Vy' ∩ Vt)) := hopen_t.inter hV₀_open
      filter_upwards [hO_open.mem_nhds hmemO] with q ⟨⟨w₁,⟨⟨hw₁U,hw₁Ut⟩,_⟩,hw₁q⟩,⟨w₂,⟨hw₂V,hw₂Vt⟩,hw₂q⟩⟩
      obtain ⟨fs₁,_,hfs₁x,hfs₁y⟩ := hfact₁ s₁ hs₁
      obtain ⟨fs₂,_,hfs₂x,hfs₂y⟩ := hfact₁ s₂ hs₂
      have hps : pair (u s₁) (u s₂) w₁ = pair (u s₁) (u s₂) w₂ := by
        funext i; fin_cases i
        · exact (hfs₁x hw₁Ut).trans ((congrArg fs₁ (hw₁q.trans hw₂q.symm)).trans (hfs₁y hw₂Vt).symm)
        · exact (hfs₂x hw₁Ut).trans ((congrArg fs₂ (hw₁q.trans hw₂q.symm)).trans (hfs₂y hw₂Vt).symm)
      have hΦw₁ : pair (u s₁) (u s₂) w₁ = Φ (pair (u t₁) (u t₂) w₁) := hΦ_eq hw₁U.1
      have hΨw₂ : pair (u t₁) (u t₂) w₂ = Ψ (pair (u s₁) (u s₂) w₂) := hΨ_eq hw₂V.1
      calc Ψ (Φ q) = Ψ (Φ (pair (u t₁) (u t₂) w₁)) := by rw [hw₁q]
        _ = Ψ (pair (u s₁) (u s₂) w₁) := by rw [← hΦw₁]
        _ = Ψ (pair (u s₁) (u s₂) w₂) := by rw [hps]
        _ = pair (u t₁) (u t₂) w₂ := hΨw₂.symm
        _ = q := hw₂q
    exact fun q hq =>
      hcomp_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
        (convex_ball _ _).isPreconnected hx₁r hopen_eq hq
  have hΦΨ_id : ∀ q ∈ Metric.ball (pair (u s₁) (u s₂) y) ry, Φ (Ψ q) = q := by
    have hcomp_ana : AnalyticOnNhd ℝ (Φ ∘ Ψ) (Metric.ball (pair (u s₁) (u s₂) y) ry) :=
      fun q hq => AnalyticAt.comp (g := Φ) (f := Ψ)
        (hΦ_ana _ (hbx (hrx_sub (hry_sub hq).2).1)) (hΨ_ana _ (hby (hry_sub hq).1))
    obtain ⟨Us,Vs,Ws,hUso,hVso,hWso,hy₁Us,hx₁Vs,hUsB,hVsB,hq₁Ws,hUsW,hVsW,hfacs₁⟩ := hrel₁s.2.2
    have hOs_open : IsOpen (Vy' ∩ Us ∩ pair (u s₁) (u s₂) ⁻¹' Metric.ball (pair (u s₁) (u s₂) y) ry) :=
      isOpen_iff_mem_nhds.mpr fun w hw =>
        Filter.inter_mem ((hVy'o.inter hUso).mem_nhds hw.1)
          ((pair_continuous (h.analytic s₁ hs₁ w (hVyB hw.1.1.1)).continuousAt
            (h.analytic s₂ hs₂ w (hVyB hw.1.1.1)).continuousAt).preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds hw.2))
    have hopen_s1 : IsOpen (pair (u s₁) (u s₂) '' (Vy' ∩ Us ∩ pair (u s₁) (u s₂) ⁻¹' Metric.ball (pair (u s₁) (u s₂) y) ry)) :=
      Chart.pair_open_map ⟨hOs_open,
        fun w hw => (h.analytic s₁ hs₁ w (hVyB hw.1.1.1)).contDiffAt,
        fun w hw => (h.analytic s₂ hs₂ w (hVyB hw.1.1.1)).contDiffAt,
        fun w hw => (hVyW w hw.1.1.1).1⟩ hOs_open Subset.rfl
    have hopen_s2 : IsOpen (pair (u s₁) (u s₂) '' (Ux' ∩ Vs)) :=
      Chart.pair_open_map ⟨hUx'o.inter hVso,
        fun w hw => (h.analytic s₁ hs₁ w (hVsB hw.2)).contDiffAt,
        fun w hw => (h.analytic s₂ hs₂ w (hVsB hw.2)).contDiffAt,
        fun w hw => (hVsW w hw.2).1⟩ (hUx'o.inter hVso) Subset.rfl
    have hopen_eq : ∀ᶠ q in 𝓝 (pair (u s₁) (u s₂) y₁), (Φ ∘ Ψ) q = id q := by
      have hmemO : pair (u s₁) (u s₂) y₁ ∈
          pair (u s₁) (u s₂) '' (Vy' ∩ Us ∩ pair (u s₁) (u s₂) ⁻¹' Metric.ball (pair (u s₁) (u s₂) y) ry) ∩
          pair (u s₁) (u s₂) '' (Ux' ∩ Vs) :=
        ⟨⟨y₁,⟨⟨hy₁V,hy₁Us⟩,hy₁r⟩,rfl⟩,⟨x₁,⟨hx₁U,hx₁Vs⟩,hrel₁s.2.1.symm⟩⟩
      filter_upwards [(hopen_s1.inter hopen_s2).mem_nhds hmemO] with q ⟨⟨w₂,⟨⟨hw₂V,hw₂Us⟩,_⟩,hw₂q⟩,⟨w₁,⟨hw₁U,hw₁Vs⟩,hw₁q⟩⟩
      obtain ⟨ft₁,_,hft₁y,hft₁x⟩ := hfacs₁ t₁ ht₁
      obtain ⟨ft₂,_,hft₂y,hft₂x⟩ := hfacs₁ t₂ ht₂
      have hpt : pair (u t₁) (u t₂) w₂ = pair (u t₁) (u t₂) w₁ := by
        funext i; fin_cases i
        · exact (hft₁y hw₂Us).trans ((congrArg ft₁ (hw₂q.trans hw₁q.symm)).trans (hft₁x hw₁Vs).symm)
        · exact (hft₂y hw₂Us).trans ((congrArg ft₂ (hw₂q.trans hw₁q.symm)).trans (hft₂x hw₁Vs).symm)
      have hΨw₂ : pair (u t₁) (u t₂) w₂ = Ψ (pair (u s₁) (u s₂) w₂) := hΨ_eq hw₂V.1
      have hΦw₁ : pair (u s₁) (u s₂) w₁ = Φ (pair (u t₁) (u t₂) w₁) := hΦ_eq hw₁U.1
      calc Φ (Ψ q) = Φ (Ψ (pair (u s₁) (u s₂) w₂)) := by rw [hw₂q]
        _ = Φ (pair (u t₁) (u t₂) w₂) := by rw [← hΨw₂]
        _ = Φ (pair (u t₁) (u t₂) w₁) := by rw [hpt]
        _ = pair (u s₁) (u s₂) w₁ := hΦw₁.symm
        _ = q := hw₁q
    exact fun q hq =>
      hcomp_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
        (convex_ball _ _).isPreconnected hy₁r hopen_eq hq
  let Vy'' : Set Point := Vy' ∩ pair (u s₁) (u s₂) ⁻¹' Metric.ball (pair (u s₁) (u s₂) y) ry
  have hVy''o : IsOpen Vy'' := isOpen_iff_mem_nhds.mpr fun w hw =>
    Filter.inter_mem (hVy'o.mem_nhds hw.1)
      ((pair_continuous (h.analytic s₁ hs₁ w (hVyB hw.1.1)).continuousAt
        (h.analytic s₂ hs₂ w (hVyB hw.1.1)).continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds hw.2))
  let Ux'' : Set Point := Ux' ∩ pair (u t₁) (u t₂) ⁻¹' Metric.ball (pair (u t₁) (u t₂) x) rx
  have hUx''o : IsOpen Ux'' := isOpen_iff_mem_nhds.mpr fun w hw =>
    Filter.inter_mem (hUx'o.mem_nhds hw.1)
      ((pair_continuous (h.analytic t₁ ht₁ w (hUxB hw.1.1)).continuousAt
        (h.analytic t₂ ht₂ w (hUxB hw.1.1)).continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds hw.2))
  apply hnot
  refine ⟨hx,hy,t₁,ht₁,t₂,ht₂,Ux'',Vy'',Metric.ball (pair (u t₁) (u t₂) x) rx,
    hUx''o,hVy''o,Metric.isOpen_ball,⟨⟨hxUx,Metric.mem_ball_self hδx⟩,Metric.mem_ball_self hrx_pos⟩,
    ⟨⟨hyVy,Metric.mem_ball_self hδy⟩,Metric.mem_ball_self hry_pos⟩,
    fun w hw => hUxB hw.1.1,fun w hw => hVyB hw.1.1,hp_eq_xy.1,Metric.mem_ball_self hrx_pos,
    fun w hw => ⟨(hUxW w hw.1.1).1,hw.2⟩,
    fun w hw => ⟨regular_factor_g (h.analytic s₁ hs₁ w (hVyB hw.1.1)).differentiableAt
        (h.analytic s₂ hs₂ w (hVyB hw.1.1)).differentiableAt
        (hΨ_ana _ (hby hw.1.2)).differentiableAt
        (hΨ_eq.eventuallyEq_of_mem (hVyo.mem_nhds hw.1.1)) (hVyW w hw.1.1).1
        (det_comp_eq_one (hΨ_ana _ (hby hw.1.2)).differentiableAt
          (hΦ_ana _ (hbx (hrx_sub (hry_sub hw.2).2).1)).differentiableAt
          (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw.2) hΦΨ_id)),
      by
        have he := hΨ_eq hw.1.1
        rw [he]; exact (hry_sub hw.2).2⟩,
    fun t ht => ?_⟩
  obtain ⟨ft,hft_ana,hft_x⟩ := hfacx t ht
  obtain ⟨kt,hkt_ana,hkt_y⟩ := hfacy t ht
  let kt' : Labels → ℝ := kt ∘ Φ
  have hkt'_ana : AnalyticOnNhd ℝ kt' (Metric.ball (pair (u t₁) (u t₂) x) rx) :=
    fun q hq => AnalyticAt.comp (g := kt) (f := Φ)
      (hkt_ana _ (hby (hrx_sub hq).2)) (hΦ_ana _ (hbx (hrx_sub hq).1))
  have hft_eq_kt' : EqOn ft kt' (Metric.ball (pair (u t₁) (u t₂) x) rx) := by
    have hV₀_open : IsOpen (pair (u t₁) (u t₂) '' (Vy' ∩ Vt)) :=
      Chart.pair_open_map ⟨hVy'o.inter hVto,
        fun w hw => (h.analytic t₁ ht₁ w (hVtB hw.2)).contDiffAt,
        fun w hw => (h.analytic t₂ ht₂ w (hVtB hw.2)).contDiffAt,
        fun w hw => (hVtW w hw.2).1⟩ (hVy'o.inter hVto) Subset.rfl
    have hmemO : pair (u t₁) (u t₂) x₁ ∈
        pair (u t₁) (u t₂) '' (Ux' ∩ Ut ∩ pair (u t₁) (u t₂) ⁻¹' Metric.ball (pair (u t₁) (u t₂) x) rx) ∩
        pair (u t₁) (u t₂) '' (Vy' ∩ Vt) :=
      ⟨⟨x₁,⟨⟨hx₁U,hx₁Ut⟩,hx₁r⟩,rfl⟩,⟨y₁,⟨hy₁V,hy₁Vt⟩,hrel₁t.2.1.symm⟩⟩
    have hev : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) x₁), ft q = kt' q := by
      filter_upwards [(hopen_t.inter hV₀_open).mem_nhds hmemO]
        with q ⟨⟨w₁,⟨⟨hw₁U,hw₁Ut⟩,_⟩,hw₁q⟩,⟨w₂,⟨hw₂V,hw₂Vt⟩,hw₂q⟩⟩
      obtain ⟨gt,_,hgt_x,hgt_y⟩ := hfact₁ t ht
      obtain ⟨fs₁,_,hfs₁x,hfs₁y⟩ := hfact₁ s₁ hs₁
      obtain ⟨fs₂,_,hfs₂x,hfs₂y⟩ := hfact₁ s₂ hs₂
      have hps : pair (u s₁) (u s₂) w₁ = pair (u s₁) (u s₂) w₂ := by
        funext i; fin_cases i
        · exact (hfs₁x hw₁Ut).trans ((congrArg fs₁ (hw₁q.trans hw₂q.symm)).trans (hfs₁y hw₂Vt).symm)
        · exact (hfs₂x hw₁Ut).trans ((congrArg fs₂ (hw₁q.trans hw₂q.symm)).trans (hfs₂y hw₂Vt).symm)
      have h1 : ft q = u t w₁ := by rw [← hw₁q]; exact (hft_x hw₁U.1).symm
      have h2 : u t w₁ = u t w₂ := (hgt_x hw₁Ut).trans ((congrArg gt (hw₁q.trans hw₂q.symm)).trans (hgt_y hw₂Vt).symm)
      have h3 : u t w₂ = kt (pair (u s₁) (u s₂) w₂) := hkt_y hw₂V.1
      have h4 : pair (u s₁) (u s₂) w₂ = Φ q := by rw [← hps,hΦ_eq hw₁U.1,Function.comp_apply,hw₁q]
      rw [h1,h2,h3,h4]; rfl
    exact (hft_ana.mono (fun q hq => hbx (hrx_sub hq).1)).eqOn_of_preconnected_of_eventuallyEq
      hkt'_ana (convex_ball _ _).isPreconnected hx₁r hev
  refine ⟨ft,hft_ana.mono (fun q hq => hbx (hrx_sub hq).1),
    fun w hw => hft_x hw.1.1,
    fun w hw => ?_⟩
  have h1 : u t w = kt (pair (u s₁) (u s₂) w) := hkt_y hw.1.1
  have h2 : Φ (pair (u t₁) (u t₂) w) = pair (u s₁) (u s₂) w := by
    rw [hΨ_eq hw.1.1,Function.comp_apply,hΦΨ_id _ hw.2]
  have h3 : ft (pair (u t₁) (u t₂) w) = kt (Φ (pair (u t₁) (u t₂) w)) :=
    hft_eq_kt' (by rw [hΨ_eq hw.1.1]; exact (hry_sub hw.2).2)
  change u t w = ft (pair (u t₁) (u t₂) w)
  rw [h3,h2,h1]

/-- When all snapshots factor through full fibres of `Chart B a b`,
`H_q` is an allowed selection inside `E_rel` (`thm:surfaces(1)`). -/
theorem Hq_isAllowed (h : System B I a b u)
    (hfac : ∀ t ∈ I, basicOnFibres a b B (u t)) :
    IsAllowed h (Hq a b B) := by
  have hsub : ∀ x y, Hq a b B x y → ERel u I B x y := by
    rintro x y ⟨hx,hy,hp_ab⟩
    obtain ⟨t₁,ht₁,t₂,ht₂,hrx⟩ := spanning_pair (h.spans x hx)
    obtain ⟨F₁,hF₁,hF₁eq⟩ := global_profile h.dom h.left h.right h.reg
      (h.smooth ht₁) (hfac t₁ ht₁)
    obtain ⟨F₂,hF₂,hF₂eq⟩ := global_profile h.dom h.left h.right h.reg
      (h.smooth ht₂) (hfac t₂ ht₂)
    let Φ : Labels → Labels := fun q => ![F₁ q, F₂ q]
    have hΦ_eq (z : Point) (hz : z ∈ B) : pair (u t₁) (u t₂) z = Φ (pair a b z) := by
      funext i; fin_cases i
      · exact hF₁eq z hz
      · exact hF₂eq z hz
    have hp_t : pair (u t₁) (u t₂) x = pair (u t₁) (u t₂) y := by
      rw [hΦ_eq x hx,hΦ_eq y hy,hp_ab]
    have hry : regular (u t₁) (u t₂) y :=
      (h.toChart.global_change (h.smooth ht₁) (h.smooth ht₂)
        (hfac t₁ ht₁) (hfac t₂ ht₂) hx hrx).2 y ⟨hy,pair_eq_iff.mp hp_ab.symm⟩
    have hΦ_c2 : ContDiffAt ℝ 2 Φ (pair a b x) :=
      contDiffAt_pi.mpr fun i => by
        fin_cases i
        · exact hF₁ _ (mem_image_of_mem _ hx)
        · exact hF₂ _ (mem_image_of_mem _ hx)
    have hdet := det_factor_g ((h.left x hx).differentiableAt (by decide))
      ((h.right x hx).differentiableAt (by decide)) (hΦ_c2.differentiableAt (by decide))
      (Filter.Eventually.mono (h.dom.mem_nhds hx) fun z hz => hΦ_eq z hz) hrx
    obtain ⟨Ψ,hΨ_c2,hΨ0,hΨL,hΨR⟩ : ∃ Ψ : Labels → Labels,
        ContDiffAt ℝ 2 Ψ (pair (u t₁) (u t₂) x) ∧ Ψ (pair (u t₁) (u t₂) x) = pair a b x ∧
        (Ψ ∘ Φ =ᶠ[𝓝 (pair a b x)] id) ∧ (Φ ∘ Ψ =ᶠ[𝓝 (pair (u t₁) (u t₂) x)] id) := by
      let L : Labels →L[ℝ] Labels := fderiv ℝ Φ (pair a b x)
      have hlinj : LinearMap.ker L.toLinearMap = ⊥ := by
        rw [LinearMap.ker_eq_bot']; intro v hv
        have hvd : v = v 0 • e₁ + v 1 • e₂ := labels_decomp v
        rw [hvd,map_add,map_smul,map_smul] at hv
        have h0 : v 0 * L e₁ 0 + v 1 * L e₂ 0 = 0 := by simpa using congrFun hv 0
        have h1 : v 0 * L e₁ 1 + v 1 * L e₂ 1 = 0 := by simpa using congrFun hv 1
        funext i; fin_cases i
        · apply mul_left_cancel₀ hdet
          change (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * v 0 =
            (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * 0
          linear_combination L e₂ 1 * h0 - L e₂ 0 * h1
        · apply mul_left_cancel₀ hdet
          change (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * v 1 =
            (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * 0
          linear_combination L e₁ 0 * h1 - L e₁ 1 * h0
      have hsurj := LinearMap.range_eq_top.mpr
        (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hlinj))
      let E : Labels ≃L[ℝ] Labels := ContinuousLinearEquiv.ofBijective L hlinj hsurj
      have hFd : HasFDerivAt Φ (E : Labels →L[ℝ] Labels) (pair a b x) :=
        (hΦ_c2.differentiableAt (by decide)).hasFDerivAt
      let e := hΦ_c2.toOpenPartialHomeomorph Φ hFd (by decide)
      have hm : pair a b x ∈ e.source := hΦ_c2.mem_toOpenPartialHomeomorph_source hFd (by decide)
      have hev : Φ (pair a b x) = pair (u t₁) (u t₂) x := (hΦ_eq x hx).symm
      exact ⟨e.symm,hev ▸ hΦ_c2.to_localInverse hFd (by decide),by rw [← hev]; exact e.left_inv hm,
        Filter.Eventually.mono (e.open_source.mem_nhds hm) fun q hq => e.left_inv hq,
        hev ▸ Filter.Eventually.mono (e.open_target.mem_nhds (e.map_source hm)) fun q hq => e.right_inv hq⟩
    obtain ⟨σ,hσ_ana,hσx,hσr⟩ := analytic_pair_section (h.analytic t₁ ht₁ x hx) (h.analytic t₂ ht₂ x hx) hrx
    have hpcx := pair_continuous (h.analytic t₁ ht₁ x hx).continuousAt (h.analytic t₂ ht₂ x hx).continuousAt
    have hpcy := pair_continuous (h.analytic t₁ ht₁ y hy).continuousAt (h.analytic t₂ ht₂ y hy).continuousAt
    have hpair_x_c : ContinuousAt (pair a b) x :=
      pair_continuous (h.left x hx).continuousAt (h.right x hx).continuousAt
    have hpair_y_c : ContinuousAt (pair a b) y :=
      pair_continuous (h.left y hy).continuousAt (h.right y hy).continuousAt
    have hgoodW : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) x),
        AnalyticAt ℝ σ q ∧ σ q ∈ B ∧ (pair (u t₁) (u t₂) ∘ σ) q = q ∧ (Φ ∘ Ψ) q = q ∧
        Ψ q ∈ pair a b '' B ∧ (Ψ ∘ Φ) (pair a b (σ q)) = pair a b (σ q) :=
      hσ_ana.eventually_analyticAt.and
        ((hσ_ana.continuousAt.eventually (by rw [hσx]; exact h.dom.mem_nhds hx)).and
          (hσr.and (hΨR.and ((hΨ_c2.continuousAt.eventually
            (by rw [hΨ0]; exact (h.pair_open_map h.dom Subset.rfl).mem_nhds (mem_image_of_mem _ hx))).and
            (((show ContinuousAt (pair a b) (σ (pair (u t₁) (u t₂) x)) by
                rw [hσx]; exact hpair_x_c).comp hσ_ana.continuousAt).eventually
              (by change ∀ᶠ w in 𝓝 (pair a b (σ (pair (u t₁) (u t₂) x))), (Ψ ∘ Φ) w = w
                  rw [hσx]; exact hΨL.mono fun _ hw => hw))))))
    obtain ⟨W,hWsub,hWo,hpW⟩ := mem_nhds_iff.mp hgoodW
    have hgoodU : ∀ᶠ z in 𝓝 x, z ∈ B ∧ regular (u t₁) (u t₂) z ∧ pair (u t₁) (u t₂) z ∈ W ∧
        Ψ (Φ (pair a b z)) = pair a b z :=
      Filter.Eventually.and (h.dom.mem_nhds hx)
        (Filter.Eventually.and
          ((anaTangent (h.analytic t₁ ht₁ x hx) (h.analytic t₂ ht₂ x hx)).continuousAt.eventually_ne hrx)
          (Filter.Eventually.and (hpcx.eventually (hWo.mem_nhds hpW))
            (hpair_x_c.eventually hΨL)))
    have hgoodV : ∀ᶠ z in 𝓝 y, z ∈ B ∧ regular (u t₁) (u t₂) z ∧ pair (u t₁) (u t₂) z ∈ W ∧
        Ψ (Φ (pair a b z)) = pair a b z :=
      Filter.Eventually.and (h.dom.mem_nhds hy)
        (Filter.Eventually.and
          ((anaTangent (h.analytic t₁ ht₁ y hy) (h.analytic t₂ ht₂ y hy)).continuousAt.eventually_ne hry)
          (Filter.Eventually.and (hpcy.eventually (by rw [← hp_t]; exact hWo.mem_nhds hpW))
            (hpair_y_c.eventually (by rw [← hp_ab]; exact hΨL))))
    obtain ⟨U,hUsub,hUo,hxU⟩ := mem_nhds_iff.mp hgoodU
    obtain ⟨V,hVsub,hVo,hyV⟩ := mem_nhds_iff.mp hgoodV
    refine ⟨hx,hy,t₁,ht₁,t₂,ht₂,U,V,W,hUo,hVo,hWo,hxU,hyV,
      fun z hz => (hUsub hz).1,fun z hz => (hVsub hz).1,hp_t,hpW,
      fun z hz => ⟨(hUsub hz).2.1,(hUsub hz).2.2.1⟩,
      fun z hz => ⟨(hVsub hz).2.1,(hVsub hz).2.2.1⟩,fun t ht => ?_⟩
    obtain ⟨Ft,_,hFteq⟩ := global_profile h.dom h.left h.right h.reg (h.smooth ht) (hfac t ht)
    let ft : Labels → ℝ := u t ∘ σ
    have hft_eq (q : Labels) (hq : q ∈ W) : ft q = Ft (Ψ q) := by
      obtain ⟨_,hσB,hσid,hΦΨ,_,hΨσ⟩ := hWsub hq
      have h1 : pair a b (σ q) = Ψ q := by
        have hq1 : Φ (pair a b (σ q)) = q := (hΦ_eq (σ q) hσB).symm.trans hσid
        have hq2 : Ψ (Φ (pair a b (σ q))) = Ψ q := congrArg Ψ hq1
        exact hΨσ.symm.trans hq2
      change u t (σ q) = Ft (Ψ q)
      rw [hFteq (σ q) hσB,h1]
    exact ⟨ft,fun q hq => AnalyticAt.comp (g := u t) (f := σ)
        (h.analytic t ht (σ q) (hWsub hq).2.1) (hWsub hq).1,
      fun z hz => by
        obtain ⟨hzB,_,hzW,hzinv⟩ := hUsub hz
        change u t z = ft (pair (u t₁) (u t₂) z)
        rw [hft_eq _ hzW,hΦ_eq z hzB,hzinv,hFteq z hzB],
      fun z hz => by
        obtain ⟨hzB,_,hzW,hzinv⟩ := hVsub hz
        change u t z = ft (pair (u t₁) (u t₂) z)
        rw [hft_eq _ hzW,hΦ_eq z hzB,hzinv,hFteq z hzB]⟩
  refine ⟨hsub,fun x hx => ⟨hx,hx,rfl⟩,
    fun _ _ ⟨hx,hy,hp⟩ => ⟨hy,hx,hp.symm⟩,
    fun _ _ _ ⟨hx,_,h1⟩ ⟨_,hz,h2⟩ => ⟨hx,hz,h1.trans h2⟩,?_,?_⟩
  · rintro x y ⟨hx,hy,hp_ab⟩
    obtain ⟨t₁,ht₁,t₂,ht₂,hrx⟩ := spanning_pair (h.spans x hx)
    obtain ⟨F₁,hF₁,hF₁eq⟩ := global_profile h.dom h.left h.right h.reg (h.smooth ht₁) (hfac t₁ ht₁)
    obtain ⟨F₂,hF₂,hF₂eq⟩ := global_profile h.dom h.left h.right h.reg (h.smooth ht₂) (hfac t₂ ht₂)
    let Φ : Labels → Labels := fun q => ![F₁ q, F₂ q]
    have hΦ_eq (z : Point) (hz : z ∈ B) : pair (u t₁) (u t₂) z = Φ (pair a b z) := by
      funext i; fin_cases i
      · exact hF₁eq z hz
      · exact hF₂eq z hz
    have hΦ_c2 : ContDiffAt ℝ 2 Φ (pair a b x) :=
      contDiffAt_pi.mpr fun i => by
        fin_cases i
        · exact hF₁ _ (mem_image_of_mem _ hx)
        · exact hF₂ _ (mem_image_of_mem _ hx)
    have hdet := det_factor_g ((h.left x hx).differentiableAt (by decide))
      ((h.right x hx).differentiableAt (by decide)) (hΦ_c2.differentiableAt (by decide))
      (Filter.Eventually.mono (h.dom.mem_nhds hx) fun z hz => hΦ_eq z hz) hrx
    have hinj : ∀ᶠ q : Labels × Labels in 𝓝 (pair a b x,pair a b x),
        Φ q.1 = Φ q.2 → q.1 = q.2 := by
      let L : Labels →L[ℝ] Labels := fderiv ℝ Φ (pair a b x)
      have hlinj : LinearMap.ker L.toLinearMap = ⊥ := by
        rw [LinearMap.ker_eq_bot']; intro v hv
        have hvd : v = v 0 • e₁ + v 1 • e₂ := labels_decomp v
        rw [hvd,map_add,map_smul,map_smul] at hv
        have h0 : v 0 * L e₁ 0 + v 1 * L e₂ 0 = 0 := by simpa using congrFun hv 0
        have h1 : v 0 * L e₁ 1 + v 1 * L e₂ 1 = 0 := by simpa using congrFun hv 1
        funext i; fin_cases i
        · apply mul_left_cancel₀ hdet
          change (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * v 0 =
            (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * 0
          linear_combination L e₂ 1 * h0 - L e₂ 0 * h1
        · apply mul_left_cancel₀ hdet
          change (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * v 1 =
            (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * 0
          linear_combination L e₁ 0 * h1 - L e₁ 1 * h0
      have hsurj := LinearMap.range_eq_top.mpr
        (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hlinj))
      let E : Labels ≃L[ℝ] Labels := ContinuousLinearEquiv.ofBijective L hlinj hsurj
      have hFd : HasFDerivAt Φ (E : Labels →L[ℝ] Labels) (pair a b x) :=
        (hΦ_c2.differentiableAt (by decide)).hasFDerivAt
      let e := hΦ_c2.toOpenPartialHomeomorph Φ hFd (by decide)
      have hm : pair a b x ∈ e.source := hΦ_c2.mem_toOpenPartialHomeomorph_source hFd (by decide)
      filter_upwards [(e.open_source.prod e.open_source).mem_nhds ⟨hm,hm⟩] with q ⟨hq1,hq2⟩ hfe
      exact (e.left_inv hq1).symm.trans ((congrArg e.symm hfe).trans (e.left_inv hq2))
    have hpc : ContinuousAt (fun p : Point × Point => (pair a b p.1,pair a b p.2)) (x,y) :=
      (ContinuousAt.comp (g := pair a b) (f := Prod.fst)
        (pair_continuous (h.left x hx).continuousAt (h.right x hx).continuousAt)
        continuousAt_fst).prodMk
      (ContinuousAt.comp (g := pair a b) (f := Prod.snd)
        (pair_continuous (h.left y hy).continuousAt (h.right y hy).continuousAt)
        continuousAt_snd)
    filter_upwards [hpc.eventually
        (by change ∀ᶠ q : Labels × Labels in 𝓝 (pair a b x,pair a b y), Φ q.1 = Φ q.2 → q.1 = q.2
            rw [← hp_ab]; exact hinj),
      continuousAt_fst.eventually ((anaTangent (h.analytic t₁ ht₁ x hx)
        (h.analytic t₂ ht₂ x hx)).continuousAt.eventually_ne hrx)] with p hpinj hrp hrel
    have hpair_t : pair (u t₁) (u t₂) p.1 = pair (u t₁) (u t₂) p.2 :=
      (hrel.switch_pair h ht₁ ht₂ hrp).2.1
    refine ⟨hrel.1,hrel.2.1,hpinj ?_⟩
    rw [← hΦ_eq p.1 hrel.1,← hΦ_eq p.2 hrel.2.1,hpair_t]
  · intro x y hrel hnot
    have hpc : ContinuousAt (fun p : Point × Point => (pair a b p.1,pair a b p.2)) (x,y) :=
      (ContinuousAt.comp (g := pair a b) (f := Prod.fst)
        (pair_continuous (h.left x hrel.1).continuousAt (h.right x hrel.1).continuousAt)
        continuousAt_fst).prodMk
      (ContinuousAt.comp (g := pair a b) (f := Prod.snd)
        (pair_continuous (h.left y hrel.2.1).continuousAt (h.right y hrel.2.1).continuousAt)
        continuousAt_snd)
    have hne : pair a b x ≠ pair a b y := fun he => hnot ⟨hrel.1,hrel.2.1,he⟩
    have hopen : IsOpen {q : Labels × Labels | q.1 ≠ q.2} := isClosed_diagonal.isOpen_compl
    filter_upwards [hpc.eventually (hopen.mem_nhds hne)] with p hp _ hhq
    exact hp hhq.2.2

/-- Least allowed selection `H₀ = ⋂ {H | IsAllowed h H}` (`thm:surfaces(1)`). -/
def H0 (h : System B I a b u) (x y : Point) : Prop :=
  ∀ H : Point → Point → Prop, IsAllowed h H → H x y

/-- `H₀ ⊆ H_q` whenever all snapshots factor through full fibres of `q`. -/
theorem H0_sub_Hq (h : System B I a b u)
    (hfac : ∀ t ∈ I, basicOnFibres a b B (u t)) :
    ∀ x y, H0 h x y → Hq a b B x y :=
  fun _ _ h0 => h0 (Hq a b B) (Hq_isAllowed h hfac)

/-- Uniqueness of label factorization (`thm:surfaces(2)` last sentence):
given one homeomorphic embedding `e : B/R ≃ₜ U_emb` onto an open set
`U_emb ⊆ Labels`, any label pair `(a, b)` realizing `R` factors uniquely
as `pair a b = L_emb ∘ e ∘ π_R`, where `L_emb : U_emb → pair a b '' B`
is a homeomorphism (hence injective and open). -/
theorem label_factor_unique (h : Chart B a b) {R : Setoid B}
    (hreal : ∀ x y : B, R.r x y ↔ pair a b x.val = pair a b y.val)
    {Uemb : Set Labels} (e : Quotient R ≃ₜ Uemb) :
    ∃! L : Uemb ≃ₜ (pair a b '' B),
      ∀ x : B, (L (e (Quotient.mk R x))).val = pair a b x.val := by
  let eqR : Quotient R ≃ Quotient (HqSetoid a b B) :=
    ⟨Quotient.lift (Quotient.mk (HqSetoid a b B)) fun x y hxy => Quotient.sound ((hreal x y).mp hxy),
     Quotient.lift (Quotient.mk R) fun x y hxy => Quotient.sound ((hreal x y).mpr hxy),
     fun q => by obtain ⟨x,rfl⟩ := Quotient.exists_rep q; rfl,
     fun q => by obtain ⟨x,rfl⟩ := Quotient.exists_rep q; rfl⟩
  have hcont1 : Continuous eqR := continuous_quotient_mk'.quotient_lift _
  have hcont2 : Continuous eqR.symm := continuous_quotient_mk'.quotient_lift _
  let hR : Quotient R ≃ₜ Quotient (HqSetoid a b B) :=
    ⟨eqR,hcont1,hcont2⟩
  let L0 : Uemb ≃ₜ (pair a b '' B) := e.symm.trans (hR.trans (hqHomeomorph h))
  have hL0 : ∀ x : B, (L0 (e (Quotient.mk R x))).val = pair a b x.val := fun x => by
    simp only [L0,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
    change (hqHomeomorph h (Quotient.mk (HqSetoid a b B) x)).val = pair a b x.val
    rfl
  refine ⟨L0,hL0,fun L' hL' => ?_⟩
  apply Homeomorph.ext; intro u
  obtain ⟨q,rfl⟩ := e.surjective u
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact Subtype.ext ((hL' x).trans (hL0 x).symm)

end Snapshot
end Heat.Flows