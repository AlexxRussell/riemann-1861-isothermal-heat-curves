module

public import Heat.Helmholtz.Distance

@[expose] public section

/-! A local descent lemma for a single real analytic label. The sections used
in the global argument need only agree with the label near the centre. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a t : Scalar} {x : Point} {A : Support}

/-- A coordinate chart whose first entry is the prescribed scalar. -/
lemma scalar_chart (ht : AnalyticAt ℝ t x) (hn : gradient t x ≠ 0) :
    ∃ F G : Point → Point, (∀ y, F y 0 = t y) ∧ ContinuousAt F x ∧ G (F x) = x ∧
      ContDiffAt ℝ 2 G (F x) ∧ (∀ᶠ y in 𝓝 x, G (F y) = y) ∧
      ∀ᶠ q in 𝓝 (F x), t (G q) = q 0 := by
  obtain ⟨u,hu⟩ : ∃ u : Point, gradient t x ⨯₃ u ≠ 0 := by
    by_contra! h
    apply hn
    apply proj_characterizes (d := 0) (Or.inl rfl)
    intro w
    simp [proj,← cross_anticomm (gradient t x) w,h w]
  let v := gradient t x ⨯₃ u
  let L := fun w : Point => (Support.plane w).dist 0
  have hl (w : Point) : ContDiffAt ℝ 2 (L w) x :=
    (show AnalyticAt ℝ (fun y => w ⬝ᵥ y + 0) x from
      anaAdd (anaDot analyticAt_const analyticAt_id) analyticAt_const).contDiffAt
  have hr : gradient (L v) x ⬝ᵥ (gradient t x ⨯₃ gradient (L u) x) ≠ 0 := by
    unfold L
    rw [Support.grad_plane,Support.grad_plane]
    exact dot_ne hu
  obtain ⟨G,hg,hd,he,hg'⟩ := chart_inverse ht.contDiffAt (hl u) (hl v) hr
  exact ⟨tripleMap t (L u) (L v),G,fun _ => rfl,
    (triple_smooth ht.contDiffAt (hl u) (hl v)).continuousAt,hg,hd,he,
    hg'.mono fun _ h => congrFun h 0⟩

lemma scalar_fibre {U : Set Point} {G : Point → Point} {y z : Point}
    (ho : IsOpen U) (hc : Convex ℝ U)
    (h : ∀ q ∈ U, DifferentiableAt ℝ G q ∧ AnalyticAt ℝ t (G q) ∧
      AnalyticAt ℝ a (G q) ∧ (∃ r : ℝ, gradient a (G q) = r • gradient t (G q)) ∧
      t (G q) = q 0) (hy : y ∈ U) (hz : z ∈ U) (he : y 0 = z 0) :
    a (G y) = a (G z) := by
  let γ : ℝ → Point := fun r => y + r • (z-y)
  have hl : Continuous γ := by unfold γ; fun_prop
  have h₀ : γ 0 = y := by simp [γ]
  have h₁ : γ 1 = z := by simp [γ]
  let I := γ ⁻¹' U
  have hi : IsOpen I := ho.preimage hl
  have hk : Convex ℝ I := by
    intro r hr s hs c d hc' hd hcd
    change γ (c • r + d • s) ∈ U
    have he' : γ (c • r + d • s) = c • γ r + d • γ s := by
      have hdc : d = 1-c := by linarith
      rw [hdc]
      funext i
      simp only [γ,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [he']
    exact hc hr hs hc' hd hcd
  have hd (r) (hr : r ∈ I) : HasDerivAt (a ∘ G ∘ γ) 0 r := by
    obtain ⟨hg,ht,ha,⟨c,hh⟩,_⟩ := h (γ r) hr
    have hγ : HasDerivAt γ (z-y) r := by
      have h' := ((hasDerivAt_id' r).smul_const (z-y)).const_add y
      rw [one_smul] at h'
      exact h'
    have dg := hg.hasFDerivAt.comp_hasDerivAt r hγ
    have dt := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt r dg
    have da := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt r dg
    have ht' : t ∘ G ∘ γ =ᶠ[𝓝 r] fun _ => y 0 := by
      filter_upwards [hi.mem_nhds hr] with s hs
      change t (G (γ s)) = y 0
      rw [(h _ hs).2.2.2.2]
      simp [γ,he]
    have hdz := dt.unique ((hasDerivAt_const r (y 0)).congr_of_eventuallyEq ht')
    apply da.congr_deriv
    rw [derivative_dot ha.differentiableAt,hh,smul_dotProduct,← derivative_dot ht.differentiableAt,
      hdz,smul_zero]
  have h' := constant_on_interval hi hk.isPreconnected hd 0
    (show γ 0 ∈ U by rwa [h₀]) 1 (show γ 1 ∈ U by rwa [h₁])
  simpa only [Function.comp_apply,h₀,h₁] using h'

lemma scalar_descent {P : Point → Point}
    (ht : AnalyticAt ℝ t x) (hn : gradient t x ≠ 0) (ha : AnalyticAt ℝ a x)
    (hr : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, gradient a y = r • gradient t y)
    (hp : ContinuousAt P x) (he : P x = x) (hm : ∀ᶠ y in 𝓝 x, t (P y) = t y) :
    a =ᶠ[𝓝 x] a ∘ P := by
  obtain ⟨F,G,h₀,hf,hg,hd,hi,hj⟩ := scalar_chart ht hn
  have hs : ∀ᶠ q in 𝓝 (F x), DifferentiableAt ℝ G q ∧ AnalyticAt ℝ t (G q) ∧
      AnalyticAt ℝ a (G q) ∧ (∃ r : ℝ, gradient a (G q) = r • gradient t (G q)) ∧
      t (G q) = q 0 := by
    have hh : Tendsto G (𝓝 (F x)) (𝓝 x) := by
      simpa only [hg] using hd.continuousAt.tendsto
    filter_upwards [hd.eventually (by decide),hh.eventually ht.eventually_analyticAt,
      hh.eventually ha.eventually_analyticAt,hh.eventually hr,hj] with q hq hq' hq'' hq₁ hq₂
    exact ⟨hq.differentiableAt (by decide),hq',hq'',hq₁,hq₂⟩
  obtain ⟨r,hr',hh⟩ := Metric.mem_nhds_iff.mp hs
  have hU : ∀ᶠ y in 𝓝 x, F y ∈ Metric.ball (F x) r := hf (Metric.ball_mem_nhds _ hr')
  have hP : Tendsto P (𝓝 x) (𝓝 x) := by simpa only [he] using hp.tendsto
  filter_upwards [hU,hP.eventually hU,hi,hP.eventually hi,hm] with y hy hy' h₁ h₂ h₃
  have hq : F y 0 = F (P y) 0 := by rw [h₀,h₀,h₃]
  have h' := scalar_fibre (a := a) (t := t) (G := G) Metric.isOpen_ball (convex_ball _ _)
    (fun _ h => hh h) hy hy' hq
  simpa only [h₁,h₂,Function.comp_apply] using h'

end Heat.Helmholtz
