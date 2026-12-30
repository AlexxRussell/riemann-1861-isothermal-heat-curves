module

public import Heat.Flows.FirstIntegralDeriv
public import Heat.Flows.SnapshotPencil
public import Heat.Flows.MovingChart
public import Heat.Flows.TranslationLawRanks
public import Heat.Flows.ShearGlobalModels

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology ContDiff

namespace Moving.Spatial.Parabolic
open Heat.Helmholtz Transnormal Quadratic TranslationODE

/-- Local analytic inverse of a plane map with nonzero Jacobian determinant. -/
lemma label_inverse {F : Labels → Labels} {q₀ : Labels} (hF : AnalyticAt ℝ F q₀)
    (hdet : fderiv ℝ F q₀ e₁ 0 * fderiv ℝ F q₀ e₂ 1 -
      fderiv ℝ F q₀ e₁ 1 * fderiv ℝ F q₀ e₂ 0 ≠ 0) :
    ∃ G : Labels → Labels, AnalyticAt ℝ G (F q₀) ∧ G (F q₀) = q₀ ∧
      (G ∘ F =ᶠ[𝓝 q₀] id) ∧ (F ∘ G =ᶠ[𝓝 (F q₀)] id) := by
  let L : Labels →L[ℝ] Labels := fderiv ℝ F q₀
  have hlinj : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : v 0 • L e₁ + v 1 • L e₂ = 0 := by
      have h := labels_decomp v
      rw [h,map_add,map_smul,map_smul] at hv
      exact hv
    have h0 : v 0 * L e₁ 0 + v 1 * L e₂ 0 = 0 := by simpa using congrFun hv' 0
    have h1 : v 0 * L e₁ 1 + v 1 * L e₂ 1 = 0 := by simpa using congrFun hv' 1
    funext i; fin_cases i
    · apply mul_left_cancel₀ hdet
      change (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * v 0 =
        (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * 0
      linear_combination L e₂ 1 * h0 - L e₂ 0 * h1
    · apply mul_left_cancel₀ hdet
      change (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * v 1 =
        (L e₁ 0 * L e₂ 1 - L e₁ 1 * L e₂ 0) * 0
      linear_combination L e₁ 0 * h1 - L e₁ 1 * h0
  have hsurj : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hlinj))
  let E : Labels ≃L[ℝ] Labels := ContinuousLinearEquiv.ofBijective L hlinj hsurj
  have hFd : HasFDerivAt F (E : Labels →L[ℝ] Labels) q₀ := hF.differentiableAt.hasFDerivAt
  have hFc : ContDiffAt ℝ ω F q₀ := hF.contDiffAt
  let e := hFc.toOpenPartialHomeomorph F hFd (by decide)
  have hmem : q₀ ∈ e.source := hFc.mem_toOpenPartialHomeomorph_source hFd (by decide)
  have hG_ana : AnalyticAt ℝ e.symm (F q₀) := by
    have hs : ContDiffAt ℝ ω e.symm (e q₀) := hFc.to_localInverse hFd (by decide)
    exact hs.analyticAt
  refine ⟨e.symm,hG_ana,e.left_inv hmem,
    Filter.Eventually.mono (e.open_source.mem_nhds hmem) fun q hq => e.left_inv hq,
    Filter.Eventually.mono (e.open_target.mem_nhds (e.map_source hmem)) fun w hw => e.right_inv hw⟩

private lemma pair_map_fderiv {Φ : Labels → ℝ} {q₀ : Labels} (hΦ : AnalyticAt ℝ Φ q₀) :
    let M : Labels → Labels := fun q => ![Φ q, q 1]
    fderiv ℝ M q₀ e₁ 0 = fderiv ℝ Φ q₀ e₁ ∧
    fderiv ℝ M q₀ e₁ 1 = 0 ∧
    fderiv ℝ M q₀ e₂ 0 = fderiv ℝ Φ q₀ e₂ ∧
    fderiv ℝ M q₀ e₂ 1 = 1 := by
  intro M
  have h0 : HasFDerivAt (fun q : Labels => Φ q) (fderiv ℝ Φ q₀) q₀ :=
    hΦ.differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun q : Labels => q 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) q₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have hM : HasFDerivAt M (ContinuousLinearMap.pi ![fderiv ℝ Φ q₀,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1]) q₀ :=
    hasFDerivAt_pi.mpr fun i => by match i with | 0 => exact h0 | 1 => exact h1
  have happ (v : Labels) (i : Fin 2) : fderiv ℝ M q₀ v i =
      (if i = 0 then fderiv ℝ Φ q₀ v else v 1) := by
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp q₀
      (hM.fderiv ▸ hM)
    have hdirect : HasFDerivAt (fun q : Labels => M q i)
        (if i = 0 then fderiv ℝ Φ q₀ else
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) q₀ := by
      fin_cases i
      · exact h0
      · exact h1
    have := congrArg (fun L : Labels →L[ℝ] ℝ => L v) (hcomp.unique hdirect)
    fin_cases i <;> simpa using this
  exact ⟨by simpa [e₁] using happ e₁ 0,by simpa [e₁] using happ e₁ 1,
    by simpa [e₂] using happ e₂ 0,by simpa [e₂] using happ e₂ 1⟩

private lemma pair_map_snd_fderiv {Ψ : Labels → ℝ} {q₀ : Labels} (hΨ : AnalyticAt ℝ Ψ q₀) :
    let N : Labels → Labels := fun q => ![q 0, Ψ q]
    fderiv ℝ N q₀ e₁ 0 = 1 ∧
    fderiv ℝ N q₀ e₁ 1 = fderiv ℝ Ψ q₀ e₁ ∧
    fderiv ℝ N q₀ e₂ 0 = 0 ∧
    fderiv ℝ N q₀ e₂ 1 = fderiv ℝ Ψ q₀ e₂ := by
  intro N
  have h0 : HasFDerivAt (fun q : Labels => q 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) q₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Labels => Ψ q) (fderiv ℝ Ψ q₀) q₀ :=
    hΨ.differentiableAt.hasFDerivAt
  have hN : HasFDerivAt N (ContinuousLinearMap.pi
      ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0,
        fderiv ℝ Ψ q₀]) q₀ :=
    hasFDerivAt_pi.mpr fun i => by match i with | 0 => exact h0 | 1 => exact h1
  have happ (v : Labels) (i : Fin 2) : fderiv ℝ N q₀ v i =
      (if i = 0 then v 0 else fderiv ℝ Ψ q₀ v) := by
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp q₀
      (hN.fderiv ▸ hN)
    have hdirect : HasFDerivAt (fun q : Labels => N q i)
        (if i = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
          else fderiv ℝ Ψ q₀) q₀ := by
      fin_cases i
      · exact h0
      · exact h1
    have := congrArg (fun L : Labels →L[ℝ] ℝ => L v) (hcomp.unique hdirect)
    fin_cases i <;> simpa using this
  exact ⟨by simpa [e₁] using happ e₁ 0,by simpa [e₁] using happ e₁ 1,
    by simpa [e₂] using happ e₂ 0,by simpa [e₂] using happ e₂ 1⟩

/-- Coordinate swap on `Labels`. -/
def swapL (w : Labels) : Labels := ![w 1, w 0]
/-- Reverse coordinates on `Point` (corresponding to swapping `f` and `g` in the Gram vector). -/
def swapP (v : Point) : Point := ![v 2, v 1, v 0]

private lemma swapL_ana (q : Labels) : AnalyticAt ℝ swapL q :=
  (contDiffAt_pi.mpr fun i => by
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt).analyticAt

private lemma swapP_ana (v : Point) : AnalyticAt ℝ swapP v :=
  (contDiffAt_pi.mpr fun i => by
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.contDiffAt).analyticAt

private lemma anaDotL {f g : Labels → Point} {q : Labels}
    (hf : AnalyticAt ℝ f q) (hg : AnalyticAt ℝ g q) :
    AnalyticAt ℝ (fun x => f x ⬝ᵥ g x) q := by
  have hc (k : Fin 3) : AnalyticAt ℝ (fun x => f x k * g x k) q :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).analyticAt (f q)).comp hf).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).analyticAt (g q)).comp hg)
  have heq : (fun x => f x ⬝ᵥ g x) = fun x => f x 0 * g x 0 + f x 1 * g x 1 + f x 2 * g x 2 := by
    funext x; simp [dotProduct, Fin.sum_univ_three]
  rw [heq]
  exact ((hc 0).add (hc 1)).add (hc 2)

/-- Swap the two labels of a rank-one `Pencil`. -/
lemma pencil_swap {U : Set Point} {f g : Scalar} {A H : Labels → Point} {W : Labels → Labels}
    (hP : Snapshot.Pencil U f g A H W) :
    Snapshot.Pencil U g f (swapP ∘ A ∘ swapL) (swapP ∘ H ∘ swapL) (swapL ∘ W ∘ swapL) := by
  have hswapL_ana : ∀ q : Labels, AnalyticAt ℝ swapL q := swapL_ana
  have hswapP_ana : ∀ v : Point, AnalyticAt ℝ swapP v := swapP_ana
  have hpair (z : Point) : swapL (pair g f z) = pair f g z := by
    funext i; fin_cases i <;> rfl
  have him (q : Labels) (hq : q ∈ pair g f '' U) : swapL q ∈ pair f g '' U := by
    obtain ⟨z,hz,rfl⟩ := hq
    exact ⟨z,hz,by rw [hpair]⟩
  refine ⟨⟨hP.chart.dom,hP.chart.second,hP.chart.first,
    fun z hz hc => hP.chart.reg z hz (by rw [← neg_eq_zero,cross_anticomm,hc]),
    ?_,?_⟩,
    fun q hq => (hswapP_ana _).comp ((hP.base _ (him q hq)).comp (hswapL_ana q)),
    fun q hq => (hswapP_ana _).comp ((hP.line _ (him q hq)).comp (hswapL_ana q)),
    fun q hq => (hswapL_ana _).comp ((hP.drift _ (him q hq)).comp (hswapL_ana q)),
    fun z hz hc => by
      apply hP.ne z hz
      change swapP (H (swapL (pair g f z))) = 0 at hc
      rw [hpair] at hc
      funext i; fin_cases i
      · exact congrFun hc 2
      · exact congrFun hc 1
      · exact congrFun hc 0⟩
  · intro z hz
    obtain ⟨t,hg,hd⟩ := hP.chart.image z hz
    refine ⟨t,?_,?_⟩
    · funext i
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [hpair]
      fin_cases i
      · exact congrFun hg 2
      · change gradient g z ⬝ᵥ gradient f z = A (pair f g z) 1 + t * H (pair f g z) 1
        rw [dotProduct_comm]
        exact congrFun hg 1
      · exact congrFun hg 0
    · funext i
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [hpair]
      fin_cases i
      · exact congrFun hd 1
      · exact congrFun hd 0
  · intro T hT hTo z hz
    have hsm : Same T f g g f := fun x _ y _ => and_comm
    have hc2 : Snapshot.Chart T g f :=
      ⟨hTo,fun x hx => (hP.chart.second x (hT hx)).contDiffAt,
        fun x hx => (hP.chart.first x (hT hx)).contDiffAt,
        fun x hx hc => hP.chart.reg x (hT hx) (by rw [← neg_eq_zero,cross_anticomm,hc])⟩
    have hr := (hsm.ranks ⟨hTo,fun x hx => (hP.chart.first x (hT hx)).contDiffAt,
      fun x hx => (hP.chart.second x (hT hx)).contDiffAt,fun x hx => hP.chart.reg x (hT hx)⟩
      hc2 hz).1
    exact hr.symm.trans (hP.chart.varies T hT hTo z hz)

/-- From a rank-one analytic `Pencil` with `H 2 ≠ 0` to a local
orthogonal vertical `LineChart` with vanishing radial drift `V 0 = 0`. -/
theorem of_pencil_H2 {U : Set Point} {f g : Scalar} {A H : Labels → Point} {W : Labels → Labels}
    {p : Point} (hP : Snapshot.Pencil U f g A H W) (hp : p ∈ U)
    (hdisc : ∀ z ∈ U, H (pair f g z) 0 * H (pair f g z) 2 = H (pair f g z) 1 ^ 2)
    (hH2 : H (pair f g p) 2 ≠ 0) :
    ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels),
      0 < δ ∧ ball p δ ⊆ U ∧
      LineChart (ball p δ) r s A' vertical W' V' ∧
      (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
      (∀ y ∈ ball p δ, V' (pair r s y) 0 = 0) ∧
      Same (ball p δ) f g r s := by
  let q₀ := pair f g p
  have hA_ana : AnalyticAt ℝ A q₀ := hP.base q₀ (mem_image_of_mem _ hp)
  have hH_ana : AnalyticAt ℝ H q₀ := hP.line q₀ (mem_image_of_mem _ hp)
  have hW_ana : AnalyticAt ℝ W q₀ := hP.drift q₀ (mem_image_of_mem _ hp)
  have hH2_ana : AnalyticAt ℝ (fun q => H q 2) q₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).analyticAt (H q₀) |>.comp hH_ana
  have hH1_ana : AnalyticAt ℝ (fun q => H q 1) q₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).analyticAt (H q₀) |>.comp hH_ana
  let α : Labels → ℝ := fun q => H q 1 / H q 2
  have hα_ana : AnalyticAt ℝ α q₀ := hH1_ana.div hH2_ana hH2
  obtain ⟨Φ,hΦ_ana,hΦ1_ne,hΦ_pde⟩ := FirstIntegral.exists_first_integral hα_ana
  let M : Labels → Labels := fun q => ![Φ q, q 1]
  have hM_ana : AnalyticAt ℝ M q₀ := by
    have hc : ContDiffAt ℝ ω M q₀ := by
      have h1 := hΦ_ana.contDiffAt (n := ω)
      have h2 : ContDiffAt ℝ ω (fun q : Labels => q 1) q₀ := by fun_prop
      exact contDiffAt_pi.mpr fun i => by fin_cases i; exact h1; exact h2
    exact hc.analyticAt
  have hM_fd := pair_map_fderiv hΦ_ana
  obtain ⟨M_inv,hMinv_ana,hMinv0,hMinvL,hMinvR⟩ := label_inverse hM_ana
    (by rw [hM_fd.1,hM_fd.2.1,hM_fd.2.2.1,hM_fd.2.2.2]; simpa using hΦ1_ne)
  let q₁ := M q₀
  let Φ₁ (q : Labels) : ℝ := fderiv ℝ Φ q e₁
  let Φ₂ (q : Labels) : ℝ := fderiv ℝ Φ q e₂
  have hΦd_ana (v : Labels) : AnalyticAt ℝ (fun q => fderiv ℝ Φ q v) q₀ :=
    ((hΦ_ana.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp) |>.clm_apply
      contDiffAt_const).analyticAt
  let A0' (q : Labels) : ℝ := Φ₁ q ^ 2 * (A q 0 - 2 * α q * A q 1 + α q ^ 2 * A q 2)
  let A1' (q : Labels) : ℝ := Φ₁ q * (A q 1 - α q * A q 2)
  let A2' (q : Labels) : ℝ := A q 2
  have hA_coord (i : Fin 3) : AnalyticAt ℝ (fun q => A q i) q₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt (A q₀) |>.comp hA_ana
  have hA0'_ana : AnalyticAt ℝ A0' q₀ :=
    ((hΦd_ana e₁).pow 2).mul (((hA_coord 0).sub ((analyticAt_const.mul hα_ana).mul (hA_coord 1))).add
      ((hα_ana.pow 2).mul (hA_coord 2)))
  have hA1'_ana : AnalyticAt ℝ A1' q₀ :=
    (hΦd_ana e₁).mul ((hA_coord 1).sub (hα_ana.mul (hA_coord 2)))
  have hA0'_pos : 0 < A0' q₀ := by
    obtain ⟨t₀,hg₀,_⟩ := hP.chart.image p hp
    have hfp := hP.chart.first p hp
    have hgp := hP.chart.second p hp
    let r0 : Scalar := Φ ∘ pair f g
    have hgr0 : gradient r0 p = Φ₁ q₀ • (gradient f p - α q₀ • gradient g p) := by
      rw [grad_chain hfp.differentiableAt hgp.differentiableAt hΦ_ana.differentiableAt]
      have hpde0 : Φ₂ q₀ = -α q₀ * Φ₁ q₀ := by linarith [hΦ_pde.self_of_nhds]
      change Φ₁ q₀ • gradient f p + Φ₂ q₀ • gradient g p = _
      rw [hpde0]; ext i; simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    have hne0 : gradient r0 p ≠ 0 := by
      intro hz
      have hcr : gradient r0 p ⨯₃ gradient g p = 0 := by rw [hz,map_zero,LinearMap.zero_apply]
      rw [hgr0,map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,
        map_smul,LinearMap.smul_apply,cross_self,smul_zero,sub_zero] at hcr
      exact hP.chart.reg p hp ((smul_eq_zero.mp hcr).resolve_left hΦ1_ne)
    have hdot : gradient r0 p ⬝ᵥ gradient r0 p = A0' q₀ := by
      rw [hgr0,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,dotProduct_sub,
        dotProduct_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul]
      have hg0 : gradient f p ⬝ᵥ gradient f p = A q₀ 0 + t₀ * H q₀ 0 := congrFun hg₀ 0
      have hg1 : gradient f p ⬝ᵥ gradient g p = A q₀ 1 + t₀ * H q₀ 1 := congrFun hg₀ 1
      have hg2 : gradient g p ⬝ᵥ gradient g p = A q₀ 2 + t₀ * H q₀ 2 := congrFun hg₀ 2
      have hH0 : H q₀ 0 = α q₀ ^ 2 * H q₀ 2 := by
        have hd : H q₀ 0 * H q₀ 2 = H q₀ 1 ^ 2 := hdisc p hp
        unfold α
        rw [div_pow, show H q₀ 1 ^ 2 / H q₀ 2 ^ 2 * H q₀ 2 = H q₀ 1 ^ 2 / H q₀ 2 by field_simp,
          eq_div_iff hH2]
        exact hd
      have hH1 : H q₀ 1 = α q₀ * H q₀ 2 := by
        unfold α; exact (div_mul_cancel₀ (H q₀ 1) hH2).symm
      rw [hg0,dotProduct_comm (gradient g p) (gradient f p),hg1,hg2,hH0,hH1]
      simp only [smul_eq_mul,A0']; ring
    rw [← hdot]; exact dot_pos hne0
  let β : Labels → ℝ := fun w =>
    A1' (M_inv (swapL w)) / A0' (M_inv (swapL w))
  have hsw_ana : ∀ w : Labels, AnalyticAt ℝ swapL w := swapL_ana
  have hβ_ana : AnalyticAt ℝ β (swapL q₁) := by
    have hss : swapL (swapL q₁) = q₁ := by funext i; fin_cases i <;> rfl
    have hMinv_sw : AnalyticAt ℝ (fun w => M_inv (swapL w)) (swapL q₁) :=
      AnalyticAt.comp (g := M_inv) (f := swapL) (by rwa [hss]) (hsw_ana _)
    have hq_eq : M_inv (swapL (swapL q₁)) = q₀ := by rw [hss]; exact hMinv0
    exact (AnalyticAt.comp (g := A1') (f := fun w => M_inv (swapL w)) (by rwa [hq_eq]) hMinv_sw).div
      (AnalyticAt.comp (g := A0') (f := fun w => M_inv (swapL w)) (by rwa [hq_eq]) hMinv_sw)
      (by rw [hq_eq]; exact hA0'_pos.ne')
  obtain ⟨Ψ₀,hΨ₀_ana,hΨ₀1_ne,hΨ₀_pde⟩ := FirstIntegral.exists_first_integral hβ_ana
  let Ψ : Labels → ℝ := fun w => Ψ₀ (swapL w)
  have hΨ_ana : AnalyticAt ℝ Ψ q₁ := hΨ₀_ana.comp (hsw_ana q₁)
  have hΨ_fd (w : Labels) (hw : DifferentiableAt ℝ Ψ₀ (swapL w)) :
      fderiv ℝ Ψ w e₁ = fderiv ℝ Ψ₀ (swapL w) e₂ ∧
      fderiv ℝ Ψ w e₂ = fderiv ℝ Ψ₀ (swapL w) e₁ := by
    let swLM : Labels →ₗ[ℝ] Labels :=
      { toFun := swapL
        map_add' := fun x y => by funext i; fin_cases i <;> rfl
        map_smul' := fun c x => by funext i; fin_cases i <;> rfl }
    let swL : Labels →L[ℝ] Labels := swLM.toContinuousLinearMap
    have hsw_f : HasFDerivAt swapL swL w := swL.hasFDerivAt
    have hc := hw.hasFDerivAt.comp w hsw_f
    have heq : fderiv ℝ Ψ w = (fderiv ℝ Ψ₀ (swapL w)).comp swL := hc.fderiv
    constructor
    · rw [heq]; change fderiv ℝ Ψ₀ (swapL w) (swapL e₁) = fderiv ℝ Ψ₀ (swapL w) e₂
      exact congrArg _ (by funext i; fin_cases i <;> rfl)
    · rw [heq]; change fderiv ℝ Ψ₀ (swapL w) (swapL e₂) = fderiv ℝ Ψ₀ (swapL w) e₁
      exact congrArg _ (by funext i; fin_cases i <;> rfl)
  have hΨ2_ne : fderiv ℝ Ψ q₁ e₂ ≠ 0 := by
    rw [(hΨ_fd q₁ hΨ₀_ana.differentiableAt).2]; exact hΨ₀1_ne
  let N : Labels → Labels := fun w => ![w 0, Ψ w]
  have hN_ana : AnalyticAt ℝ N q₁ :=
    (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt
      · exact hΨ_ana.contDiffAt (n := ω)).analyticAt
  have hN_fd := pair_map_snd_fderiv hΨ_ana
  obtain ⟨N_inv,hNinv_ana,hNinv0,hNinvL,hNinvR⟩ := label_inverse hN_ana
    (by rw [hN_fd.1,hN_fd.2.1,hN_fd.2.2.1,hN_fd.2.2.2]; simpa using hΨ2_ne)
  let q₂ := N q₁
  let Q_inv : Labels → Labels := M_inv ∘ N_inv
  have hNinv_q2 : N_inv q₂ = q₁ := hNinv0
  have hQinv_ana : AnalyticAt ℝ Q_inv q₂ :=
    AnalyticAt.comp (g := M_inv) (f := N_inv) (by rwa [hNinv_q2]) hNinv_ana
  have hQinv0 : Q_inv q₂ = q₀ := by
    change M_inv (N_inv q₂) = q₀
    rw [hNinv_q2]; exact hMinv0
  let r : Scalar := Φ ∘ pair f g
  let s : Scalar := Ψ ∘ pair r g
  let Ψ₁ (w : Labels) : ℝ := fderiv ℝ Ψ w e₁
  let Ψ₂ (w : Labels) : ℝ := fderiv ℝ Ψ w e₂
  have hΨd_ana (v : Labels) : AnalyticAt ℝ (fun w => fderiv ℝ Ψ w v) q₁ :=
    ((hΨ_ana.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp) |>.clm_apply
      contDiffAt_const).analyticAt
  have hnormΦ_ana : AnalyticAt ℝ (normal Φ) q₀ := by
    have hH2 := (hΦ_ana.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp) |>.fderiv_right (m := ω) (by simp)
    refine (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (hH2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
      · exact ((hH2.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
          ((hH2.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
      · exact (hH2.clm_apply contDiffAt_const).clm_apply contDiffAt_const).analyticAt
  have hnormΨ_ana : AnalyticAt ℝ (normal Ψ) q₁ := by
    have hH2 := (hΨ_ana.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp) |>.fderiv_right (m := ω) (by simp)
    refine (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (hH2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
      · exact ((hH2.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
          ((hH2.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
      · exact (hH2.clm_apply contDiffAt_const).clm_apply contDiffAt_const).analyticAt
  let baseS (q : Labels) : ℝ :=
    Ψ₁ (M q) ^ 2 * A0' q + 2 * Ψ₁ (M q) * Ψ₂ (M q) * A1' q + Ψ₂ (M q) ^ 2 * A2' q
  let slopeS (q : Labels) : ℝ := Ψ₂ (M q) ^ 2 * H q 2
  let W0r (q : Labels) : ℝ := normal Φ q ⬝ᵥ A q + fderiv ℝ Φ q (W q)
  let V0r (q : Labels) : ℝ := normal Φ q ⬝ᵥ H q
  let Wraw (q : Labels) : Labels :=
    ![W0r q, normal Ψ (M q) ⬝ᵥ ![A0' q, A1' q, A2' q] + fderiv ℝ Ψ (M q) ![W0r q, W q 1]]
  let Vraw (q : Labels) : Labels :=
    ![V0r q, normal Ψ (M q) 2 * H q 2 + Ψ₁ (M q) * V0r q]
  let A' (z : Labels) : Point := ![A0' (Q_inv z), 0, 0]
  let V' (z : Labels) : Labels := (slopeS (Q_inv z))⁻¹ • Vraw (Q_inv z)
  let W' (z : Labels) : Labels :=
    Wraw (Q_inv z) - (baseS (Q_inv z) / slopeS (Q_inv z)) • Vraw (Q_inv z)
  have hslope0 : slopeS q₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hΨ2_ne) hH2
  have hbaseS_ana : AnalyticAt ℝ baseS q₀ := by
    have hΨ1M : AnalyticAt ℝ (fun q => Ψ₁ (M q)) q₀ :=
      AnalyticAt.comp (g := Ψ₁) (f := M) (hΨd_ana e₁) hM_ana
    have hΨ2M : AnalyticAt ℝ (fun q => Ψ₂ (M q)) q₀ :=
      AnalyticAt.comp (g := Ψ₂) (f := M) (hΨd_ana e₂) hM_ana
    exact ((hΨ1M.pow 2).mul hA0'_ana |>.add
      (((analyticAt_const.mul hΨ1M).mul hΨ2M).mul hA1'_ana)).add ((hΨ2M.pow 2).mul (hA_coord 2))
  have hslopeS_ana : AnalyticAt ℝ slopeS q₀ :=
    ((AnalyticAt.comp (g := Ψ₂) (f := M) (hΨd_ana e₂) hM_ana).pow 2).mul hH2_ana
  have hW0r_ana : AnalyticAt ℝ W0r q₀ := by
    have hfd : AnalyticAt ℝ (fun q => fderiv ℝ Φ q (W q)) q₀ :=
      ((hΦ_ana.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp) |>.clm_apply
        (hW_ana.contDiffAt (n := ω))).analyticAt
    exact (anaDotL hnormΦ_ana hA_ana).add hfd
  have hV0r_ana : AnalyticAt ℝ V0r q₀ := anaDotL hnormΦ_ana hH_ana
  have hWraw_ana : AnalyticAt ℝ Wraw q₀ := by
    have hAvec : AnalyticAt ℝ (fun q => (![A0' q, A1' q, A2' q] : Point)) q₀ :=
      (contDiffAt_pi.mpr fun i => by
        fin_cases i
        · exact hA0'_ana.contDiffAt (n := ω)
        · exact hA1'_ana.contDiffAt (n := ω)
        · exact (hA_coord 2).contDiffAt (n := ω)).analyticAt
    have hWvec : AnalyticAt ℝ (fun q => (![W0r q, W q 1] : Labels)) q₀ :=
      (contDiffAt_pi.mpr fun i => by
        fin_cases i
        · exact hW0r_ana.contDiffAt (n := ω)
        · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt
            (W q₀) |>.comp hW_ana).contDiffAt (n := ω)).analyticAt
    have hfd : AnalyticAt ℝ (fun q => fderiv ℝ Ψ (M q) ![W0r q, W q 1]) q₀ :=
      (((hΨ_ana.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp)).comp q₀
        (hM_ana.contDiffAt (n := ω)) |>.clm_apply (hWvec.contDiffAt (n := ω))).analyticAt
    exact (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact hW0r_ana.contDiffAt (n := ω)
      · exact ((anaDotL (hnormΨ_ana.comp hM_ana) hAvec).add hfd).contDiffAt (n := ω)).analyticAt
  have hVraw_ana : AnalyticAt ℝ Vraw q₀ := by
    have hnormΨM : AnalyticAt ℝ (fun q => normal Ψ (M q)) q₀ :=
      AnalyticAt.comp (g := normal Ψ) (f := M) hnormΨ_ana hM_ana
    have hn2 : AnalyticAt ℝ (fun q => normal Ψ (M q) 2) q₀ :=
      AnalyticAt.comp (g := fun v : Point => v 2) (f := fun q => normal Ψ (M q))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).analyticAt (normal Ψ q₁))
        hnormΨM
    exact (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact hV0r_ana.contDiffAt (n := ω)
      · exact ((hn2.mul hH2_ana).add
          ((AnalyticAt.comp (g := Ψ₁) (f := M) (hΨd_ana e₁) hM_ana).mul hV0r_ana)).contDiffAt (n := ω)).analyticAt
  have hpair_cont := pair_continuous (hP.chart.first p hp).continuousAt (hP.chart.second p hp).continuousAt
  have hr_cont : ContinuousAt r p := hΦ_ana.continuousAt.comp hpair_cont
  have hpair_rg_cont := pair_continuous hr_cont (hP.chart.second p hp).continuousAt
  have hgood :=
    Filter.Eventually.and (hP.chart.dom.mem_nhds hp)
    (Filter.Eventually.and (hpair_cont.eventually (hΦ_ana.eventually_analyticAt.and
      (hM_ana.eventually_analyticAt.and (hMinvL.and
      (hΦ_pde.and ((hΦd_ana e₁).continuousAt.eventually_ne hΦ1_ne |>.and
      (hH2_ana.continuousAt.eventually_ne hH2 |>.and
      (hA0'_ana.continuousAt.eventually_ne hA0'_pos.ne' |>.and
      (hslopeS_ana.continuousAt.eventually_ne hslope0)))))))))
    (hpair_rg_cont.eventually (hΨ_ana.eventually_analyticAt.and
      (hNinvL.and ((hΨd_ana e₂).continuousAt.eventually_ne hΨ2_ne |>.and
      ((hsw_ana q₁).continuousAt.eventually hΨ₀_pde |>.and
      ((hsw_ana q₁).continuousAt.eventually
        (hΨ₀_ana.eventually_analyticAt.mono fun _ h => h.differentiableAt))))))))
  obtain ⟨δ,hδ,hball⟩ := Sharp.local_ball hgood
  let B := ball p δ
  have hB_sub : B ⊆ U := fun y hy => (hball y hy).1
  have hpair_rg_eq (y : Point) : pair r g y = M (pair f g y) := rfl
  have hpair_rs_eq (y : Point) : pair r s y = N (M (pair f g y)) := rfl
  have pair_ana {f₁ g₁ : Scalar} {y : Point}
      (hf₁ : AnalyticAt ℝ f₁ y) (hg₁ : AnalyticAt ℝ g₁ y) : AnalyticAt ℝ (pair f₁ g₁) y :=
    (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact hf₁.contDiffAt (n := ω)
      · exact hg₁.contDiffAt (n := ω)).analyticAt
  have hr_ana : AnalyticOnNhd ℝ r B := fun y hy =>
    (hball y hy).2.1.1.comp (pair_ana (hP.chart.first y (hB_sub hy)) (hP.chart.second y (hB_sub hy)))
  have hs_ana : AnalyticOnNhd ℝ s B := fun y hy =>
    (hball y hy).2.2.1.comp (pair_ana (hr_ana y hy) (hP.chart.second y (hB_sub hy)))
  have hQinv_eq (y : Point) (hy : y ∈ B) : Q_inv (pair r s y) = pair f g y := by
    change M_inv (N_inv (N (M (pair f g y)))) = pair f g y
    rw [show N_inv (N (M (pair f g y))) = M (pair f g y) from (hball y hy).2.2.2.1]
    exact (hball y hy).2.1.2.2.1
  have hsame : Same B f g r s := by
    intro y hy z hz
    constructor
    · rintro ⟨h1,h2⟩
      have hp_eq : pair f g y = pair f g z := pair_eq_iff.mpr ⟨h1,h2⟩
      exact pair_eq_iff.mp (by rw [hpair_rs_eq y,hpair_rs_eq z,hp_eq])
    rintro ⟨h1,h2⟩
    have hp_eq : pair r s y = pair r s z := pair_eq_iff.mpr ⟨h1,h2⟩
    have := congrArg Q_inv hp_eq
    rw [hQinv_eq y hy,hQinv_eq z hz] at this
    exact pair_eq_iff.mp this
  have hgrad_r (y : Point) (hy : y ∈ B) :
      gradient r y = Φ₁ (pair f g y) • (gradient f y - α (pair f g y) • gradient g y) := by
    have hpde_y := (hball y hy).2.1.2.2.2.1
    rw [grad_chain (hP.chart.first y (hB_sub hy)).differentiableAt
      (hP.chart.second y (hB_sub hy)).differentiableAt (hball y hy).2.1.1.differentiableAt]
    have h2 : Φ₂ (pair f g y) = -α (pair f g y) * Φ₁ (pair f g y) := by linarith
    change Φ₁ (pair f g y) • gradient f y + Φ₂ (pair f g y) • gradient g y = _
    rw [h2]; ext i; simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  have hgram_rg (y : Point) (hy : y ∈ B) :
      ∃ t : ℝ, gram r g y = ![A0' (pair f g y), A1' (pair f g y), A2' (pair f g y) + t * H (pair f g y) 2] := by
    obtain ⟨t,hg,_⟩ := hP.chart.image y (hB_sub hy)
    refine ⟨t,?_⟩
    have hg0 : gradient f y ⬝ᵥ gradient f y = A (pair f g y) 0 + t * H (pair f g y) 0 := congrFun hg 0
    have hg1 : gradient f y ⬝ᵥ gradient g y = A (pair f g y) 1 + t * H (pair f g y) 1 := congrFun hg 1
    have hg2 : gradient g y ⬝ᵥ gradient g y = A (pair f g y) 2 + t * H (pair f g y) 2 := congrFun hg 2
    have hH2y : H (pair f g y) 2 ≠ 0 := (hball y hy).2.1.2.2.2.2.2.1
    have hH0 : H (pair f g y) 0 = α (pair f g y) ^ 2 * H (pair f g y) 2 := by
      have hd : H (pair f g y) 0 * H (pair f g y) 2 = H (pair f g y) 1 ^ 2 := hdisc y (hB_sub hy)
      unfold α
      rw [div_pow, show H (pair f g y) 1 ^ 2 / H (pair f g y) 2 ^ 2 * H (pair f g y) 2 =
        H (pair f g y) 1 ^ 2 / H (pair f g y) 2 by field_simp, eq_div_iff hH2y]
      exact hd
    have hH1 : H (pair f g y) 1 = α (pair f g y) * H (pair f g y) 2 := by
      unfold α; exact (div_mul_cancel₀ _ hH2y).symm
    funext i; fin_cases i
    · change gradient r y ⬝ᵥ gradient r y = A0' (pair f g y)
      rw [hgrad_r y hy,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,dotProduct_sub,
        dotProduct_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,
        hg0,dotProduct_comm (gradient g y) (gradient f y),hg1,hg2,hH0,hH1]
      simp only [smul_eq_mul,A0']; ring
    · change gradient r y ⬝ᵥ gradient g y = A1' (pair f g y)
      rw [hgrad_r y hy,smul_dotProduct,sub_dotProduct,smul_dotProduct,hg1,hg2,hH1]
      simp only [smul_eq_mul,A1']; ring
    · exact hg2
  have hgrad_s (y : Point) (hy : y ∈ B) :
      gradient s y = Ψ₁ (pair r g y) • gradient r y + Ψ₂ (pair r g y) • gradient g y :=
    grad_chain (hr_ana y hy).differentiableAt (hP.chart.second y (hB_sub hy)).differentiableAt
      (hball y hy).2.2.1.differentiableAt
  have horth (y : Point) (hy : y ∈ B) : gradient r y ⬝ᵥ gradient s y = 0 := by
    obtain ⟨t,hrg⟩ := hgram_rg y hy
    have hrr : gradient r y ⬝ᵥ gradient r y = A0' (pair f g y) := congrFun hrg 0
    have hrg1 : gradient r y ⬝ᵥ gradient g y = A1' (pair f g y) := congrFun hrg 1
    have hA0ne : A0' (pair f g y) ≠ 0 := (hball y hy).2.1.2.2.2.2.2.2.1
    have hΨpde_y := (hball y hy).2.2.2.2.2.1
    have hsw_fd := hΨ_fd (pair r g y) (hball y hy).2.2.2.2.2.2
    have hss : swapL (swapL (pair r g y)) = pair r g y := by funext i; fin_cases i <;> rfl
    have hβ_eq : β (swapL (pair r g y)) = A1' (pair f g y) / A0' (pair f g y) := by
      unfold β; rw [hss,hpair_rg_eq y,show M_inv (M (pair f g y)) = pair f g y from (hball y hy).2.1.2.2.1]
    rw [hβ_eq,← hsw_fd.1,← hsw_fd.2] at hΨpde_y
    rw [hgrad_s y hy,dotProduct_add,dotProduct_smul,dotProduct_smul,hrr,hrg1]
    simp only [smul_eq_mul,Ψ₁,Ψ₂] at hΨpde_y ⊢
    field_simp at hΨpde_y
    linarith
  have hreg (y : Point) (hy : y ∈ B) : regular r s y := by
    intro hc
    rw [hgrad_s y hy,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add,
      hgrad_r y hy,map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,cross_self,smul_zero,sub_zero] at hc
    have h1 := (smul_eq_zero.mp hc).resolve_left (hball y hy).2.2.2.2.1
    exact hP.chart.reg y (hB_sub hy) ((smul_eq_zero.mp h1).resolve_left (hball y hy).2.1.2.2.2.2.1)
  have hline : LineChart B r s A' vertical W' V' := by
    refine ⟨open_ball _ _,hr_ana,hs_ana,hreg,?_,?_⟩
    · intro y hy
      obtain ⟨t,hg,hd⟩ := hP.chart.image y (hB_sub hy)
      have hH2y : H (pair f g y) 2 ≠ 0 := (hball y hy).2.1.2.2.2.2.2.1
      have hH0 : H (pair f g y) 0 = α (pair f g y) ^ 2 * H (pair f g y) 2 := by
        have h : H (pair f g y) 0 * H (pair f g y) 2 = H (pair f g y) 1 ^ 2 := hdisc y (hB_sub hy)
        unfold α
        rw [div_pow, show H (pair f g y) 1 ^ 2 / H (pair f g y) 2 ^ 2 * H (pair f g y) 2 =
          H (pair f g y) 1 ^ 2 / H (pair f g y) 2 by field_simp, eq_div_iff hH2y]
        exact h
      have hH1 : H (pair f g y) 1 = α (pair f g y) * H (pair f g y) 2 := by
        unfold α; exact (div_mul_cancel₀ _ hH2y).symm
      obtain ⟨t',hrg⟩ := hgram_rg y hy
      have htt' : t' = t := by
        have e1 : gradient g y ⬝ᵥ gradient g y = A (pair f g y) 2 + t' * H (pair f g y) 2 := congrFun hrg 2
        have e2 : gradient g y ⬝ᵥ gradient g y = A (pair f g y) 2 + t * H (pair f g y) 2 := congrFun hg 2
        exact mul_right_cancel₀ hH2y (by linarith)
      rw [htt'] at hrg
      have hrr : gradient r y ⬝ᵥ gradient r y = A0' (pair f g y) := congrFun hrg 0
      have hrg1 : gradient r y ⬝ᵥ gradient g y = A1' (pair f g y) := congrFun hrg 1
      have hgg : gradient g y ⬝ᵥ gradient g y = A2' (pair f g y) + t * H (pair f g y) 2 := congrFun hg 2
      have hss : gradient s y ⬝ᵥ gradient s y = baseS (pair f g y) + t * slopeS (pair f g y) := by
        rw [hgrad_s y hy,add_dotProduct,dotProduct_add,dotProduct_add,
          smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
          smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
          hrr,hrg1,dotProduct_comm (gradient g y) (gradient r y),hrg1,hgg]
        simp only [smul_eq_mul,baseS,slopeS,hpair_rg_eq y]; ring
      have hsl_ne : slopeS (pair f g y) ≠ 0 := (hball y hy).2.1.2.2.2.2.2.2.2
      have ht_eq : t = (gradient s y ⬝ᵥ gradient s y - baseS (pair f g y)) / slopeS (pair f g y) := by
        rw [hss]; field_simp; ring
      have hlap_r : laplacian r y = W0r (pair f g y) + t * V0r (pair f g y) := by
        rw [show r = Φ ∘ pair f g from rfl,
          lap_chain (hP.chart.first y (hB_sub hy)).contDiffAt
            (hP.chart.second y (hB_sub hy)).contDiffAt (hball y hy).2.1.1.contDiffAt,
          hg,hd,dotProduct_add,dotProduct_smul,smul_eq_mul,map_add,map_smul,
          Pi.zero_apply,map_zero,smul_zero,add_zero]
        simp only [W0r,V0r]; ring
      have hlap_g : laplacian g y = W (pair f g y) 1 := by
        have := congrFun hd 1; simpa [drift,pair] using this
      have hlap_s : laplacian s y = Wraw (pair f g y) 1 + t * Vraw (pair f g y) 1 := by
        rw [show s = Ψ ∘ pair r g from rfl,
          lap_chain (hr_ana y hy).contDiffAt (hP.chart.second y (hB_sub hy)).contDiffAt
            (hball y hy).2.2.1.contDiffAt,hrg]
        have hd_rg : drift r g y = ![W0r (pair f g y), W (pair f g y) 1] + t • ![V0r (pair f g y), 0] := by
          funext i; fin_cases i <;> simp [drift,pair,hlap_r,hlap_g]
        rw [hd_rg,hpair_rg_eq y]
        simp only [dot₃,Matrix.cons_val,smul_eq_mul,map_add,map_smul,Wraw,Vraw,Ψ₁]
        have he1 : fderiv ℝ Ψ (M (pair f g y)) ![V0r (pair f g y), 0] =
            fderiv ℝ Ψ (M (pair f g y)) e₁ * V0r (pair f g y) := by
          rw [linear_eval]; ring
        rw [he1]; ring
      refine ⟨gradient s y ⬝ᵥ gradient s y,?_,?_⟩
      · funext i; fin_cases i
        · simp [gram,A',vertical,Split.last,hQinv_eq y hy,hrr]
        · simp [gram,A',vertical,Split.last,horth y hy]
        · simp [gram,A',vertical,Split.last]
      · funext i; fin_cases i
        · change laplacian r y = W' (pair r s y) 0 + (gradient s y ⬝ᵥ gradient s y) * V' (pair r s y) 0
          simp only [W',V',hQinv_eq y hy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Wraw,Vraw,
            Matrix.cons_val_zero]
          field_simp; rw [hlap_r,ht_eq]; field_simp; ring
        · change laplacian s y = W' (pair r s y) 1 + (gradient s y ⬝ᵥ gradient s y) * V' (pair r s y) 1
          simp only [W',V',hQinv_eq y hy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
          rw [hlap_s,ht_eq]; field_simp; ring
    · intro T hT hTo z hz
      have hch_fg : Snapshot.Chart T f g :=
        ⟨hTo,fun y hy => (hP.chart.first y (hB_sub (hT hy))).contDiffAt,
          fun y hy => (hP.chart.second y (hB_sub (hT hy))).contDiffAt,
          fun y hy => hP.chart.reg y (hB_sub (hT hy))⟩
      have hch_rs : Snapshot.Chart T r s :=
        ⟨hTo,fun y hy => (hr_ana y (hT hy)).contDiffAt,
          fun y hy => (hs_ana y (hT hy)).contDiffAt,fun y hy => hreg y (hT hy)⟩
      exact ((hsame.restrict hT).ranks hch_fg hch_rs hz).1.symm.trans
        (hP.chart.varies T (hT.trans hB_sub) hTo z hz)
  exact ⟨δ,r,s,A',W',V',hδ,hB_sub,hline,horth,
    fun y hy => Vertical.no_drift hline horth hy,hsame⟩

end Moving.Spatial.Parabolic
end Heat.Flows
