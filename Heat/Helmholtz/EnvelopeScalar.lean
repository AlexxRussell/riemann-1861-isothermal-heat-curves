module

public import Heat.Helmholtz.EnvelopeGlue
public import Heat.Helmholtz.Descent
public import Heat.Flows.AnalyticProfile

@[expose] public section

/-! A real analytic function with gradient parallel to a submersion
factors analytically through that submersion on a connected open region. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}


variable {S : Set Point} {r w : Scalar}

lemma section_exists (hr : AnalyticAt ℝ r x) (hn : gradient r x ≠ 0) :
    ∃ σ : ℝ → Point, σ (r x) = x ∧ AnalyticAt ℝ σ (r x) ∧
      ∀ᶠ t in 𝓝 (r x), r (σ t) = t := by
  obtain ⟨u,hu⟩ : ∃ u : Point, gradient r x ⨯₃ u ≠ 0 := by
    by_contra! h
    apply hn
    apply proj_characterizes (d := 0) (Or.inl rfl)
    intro w
    simp [proj,← cross_anticomm (gradient r x) w,h w]
  let g := (Support.plane u).dist 0
  have hg : AnalyticAt ℝ g x :=
    anaAdd (anaDot analyticAt_const analyticAt_id) analyticAt_const
  have hh : regular r g x := by
    unfold regular g
    rw [Support.grad_plane]
    exact hu
  obtain ⟨l,hl,ha,he⟩ := Flows.analytic_section hr hg hh
  let k := fun t : ℝ => ![t,g x]
  have hk : AnalyticAt ℝ k (r x) := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_id
    exact contDiffAt_const
  have ha' : AnalyticAt ℝ l (k (r x)) := ha
  refine ⟨l ∘ k,hl,ha'.comp hk,?_⟩
  exact (hk.continuousAt.eventually he).mono fun _ he' => congrFun he' 0

lemma open_label (hr : AnalyticAt ℝ r x) (hn : gradient r x ≠ 0) : OpenLabel r x := by
  obtain ⟨σ,hσ,ha,he⟩ := section_exists hr hn
  refine ⟨hr.continuousAt,fun P hP => ?_⟩
  have hh : Tendsto σ (𝓝 (r x)) (𝓝 x) := by simpa only [hσ] using ha.continuousAt.tendsto
  filter_upwards [he,hh.eventually hP] with t ht ht'
  rwa [ht] at ht'

lemma scalar_profile (hr : AnalyticAt ℝ r x) (hn : gradient r x ≠ 0)
    (hw : AnalyticAt ℝ w x) (hz : ∀ᶠ y in 𝓝 x, tangent r w y = 0) :
    LocalProfile r w x := by
  obtain ⟨σ,hσ,ha,he⟩ := section_exists hr hn
  have hw' : AnalyticAt ℝ w (σ (r x)) := hσ.symm ▸ hw
  refine ⟨w ∘ σ,hw'.comp ha,?_⟩
  have hh : ∀ᶠ y in 𝓝 x, ∃ k : ℝ, gradient w y = k • gradient r y := by
    filter_upwards [hz,(anaGrad hr).continuousAt.eventually_ne hn] with y hy hy'
    exact Helmholtz.parallel hy hy'
  exact scalar_descent (P:=σ ∘ r) hr hn hw hh (ha.comp hr).continuousAt
    hσ (hr.continuousAt.eventually he)

theorem factor_scalar (ho : IsOpen S) (hc : IsPreconnected S)
    (hr : AnalyticOnNhd ℝ r S) (hn : ∀ x ∈ S, gradient r x ≠ 0)
    (hw : AnalyticOnNhd ℝ w S) (hz : ∀ x ∈ S, tangent r w x = 0) :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (r '' S) ∧ ∀ x ∈ S, w x = f (r x) :=
  glue ho hc (fun _ hx => open_label (hr _ hx) (hn _ hx))
    (fun _ hx => scalar_profile (hr _ hx) (hn _ hx) (hw _ hx) ((ho.eventually_mem hx).mono hz))

end Envelope

end Heat.Helmholtz.Fiber
