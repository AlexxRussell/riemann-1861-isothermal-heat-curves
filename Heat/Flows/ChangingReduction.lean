module

public import Heat.Flows.ChangingModes
public import Heat.Flows.LineChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Changing
open Bivariate
open scoped ContDiff


variable {B U : Set Point} {I : Set ℝ} {f g a : Scalar} {μ k t : ℝ} {u : ℝ → Scalar}
    {p : Point} {q : Labels} {F G : Labels → ℝ}

open LineChart

def base (μ : ℝ) (z : Labels) : Point := ![0,0,μ*(z 1)^2]
def symbol (z : Labels) : Point := ![1,0,(z 1)^2-1]
def flow (μ : ℝ) (z : Labels) : Labels := ![0,μ*z 1]

abbrev Data (B : Set Point) (f g : Scalar) (μ : ℝ) :=
  LineChart B f g (base μ) symbol (flow μ) (flow 1)

lemma constraint_eq (hF : AnalyticAt ℝ F q) :
    constraint (Bivariate.atPoint hF) = 0 ↔ LineChart.transverse symbol (flow 1) F =ᶠ[𝓝 q] 0 := by
  rw [constraint,evolution_expand,Subtype.ext_iff]
  change ((fun z => step e₁ (step e₁ F) z +
    (z 1 * z 1 * step e₂ (step e₂ F) z + z 1 * step e₂ F z) -
    step e₂ (step e₂ F) z) : Germ (𝓝 q) ℝ) = ((fun _ : Labels => (0:ℝ)) : Germ (𝓝 q) ℝ) ↔ _
  rw [Germ.coe_eq]
  have he : (fun z => step e₁ (step e₁ F) z +
      (z 1 * z 1 * step e₂ (step e₂ F) z + z 1 * step e₂ F z) -
      step e₂ (step e₂ F) z) =ᶠ[𝓝 q] LineChart.transverse symbol (flow 1) F := by
    filter_upwards [hF.eventually_analyticAt] with z hz
    rw [step_second _ _ hz,step_second _ _ hz]
    simp [LineChart.transverse,normal,symbol,step,flow,linear_eval]
    ring
  exact ⟨fun h => he.symm.trans h,fun h => he.trans h⟩


lemma evolution_eq (hF : AnalyticAt ℝ F q) (hG : AnalyticAt ℝ G q) :
    Bivariate.atPoint hG = Bivariate.scalar q μ * evolution (Bivariate.atPoint hF) ↔
      G =ᶠ[𝓝 q] LineChart.reduce (base μ) (flow μ) F := by
  rw [evolution_expand,Subtype.ext_iff]
  change (G : Germ (𝓝 q) ℝ) =
    ((fun z => μ * (z 1 * z 1 * step e₂ (step e₂ F) z + z 1 * step e₂ F z)) : Germ (𝓝 q) ℝ) ↔ _
  rw [Germ.coe_eq]
  have he : (fun z => μ * (z 1 * z 1 * step e₂ (step e₂ F) z + z 1 * step e₂ F z)) =ᶠ[𝓝 q]
      LineChart.reduce (base μ) (flow μ) F := by
    filter_upwards [hF.eventually_analyticAt] with z hz
    rw [step_second _ _ hz]
    simp [LineChart.reduce,normal,base,step,flow,linear_eval]
    ring
  exact ⟨fun h => h.trans he,fun h => h.trans he.symm⟩

theorem germ (h : Data B f g μ) (hn : μ ≠ 0) (hi : IsOpen I) (hu : ClassicalOn B I u)
    (hb : ∀ t ∈ I, basicOnArcs f g B (u t)) (hp : p ∈ B) (ht : t ∈ I) :
    ∃ r s a b : ℝ, u t =ᶠ[𝓝 p] form r s a b ∘ pair f g := by
  obtain ⟨H,hH⟩ := h.jets hi hu hb hp ht
  obtain ⟨h₀,he,hc,hg⟩ := hH 0
  obtain ⟨h₁,_,hc',_⟩ := hH 1
  have h₂ := (constraint_eq h₁).mpr hc'
  rw [(evolution_eq h₀ h₁).mpr hg,constraint_scale] at h₂
  obtain ⟨r,s,a,b,heq⟩ := recover h₀ ((constraint_eq h₀).mpr hc) (scalar_cancel hn h₂)
  have ht' := pair_continuous (h.first _ hp).continuousAt (h.second _ hp).continuousAt
  exact ⟨r,s,a,b,he.trans (ht'.eventually heq)⟩


def slice (f g : Scalar) (r s a b : ℝ) := form r s a b ∘ pair f g

lemma slice_eq (r s a b : ℝ) (p : Point) :
    slice f g r s a b p = r+s*f p + g p * (a*cos (f p) + b*sin (f p)) := rfl

lemma slice_analytic (h : Data B f g μ) (r s a b : ℝ) : AnalyticOnNhd ℝ (slice f g r s a b) B := by
  intro x hx
  have hq : AnalyticAt ℝ (pair f g) x := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (h.first _ hx).contDiffAt
    · exact (h.second _ hx).contDiffAt
  exact (form_analytic _ _ _ _ _).comp hq

theorem snapshot (h : Data B f g μ) (hn : μ ≠ 0) (hc : IsPreconnected B) (hne : B.Nonempty)
    (hi : IsOpen I) (hu : ClassicalOn B I u) (hb : ∀ t ∈ I, basicOnArcs f g B (u t))
    (ht : t ∈ I) :
    ∃ r s a b : ℝ, EqOn (u t) (slice f g r s a b) B := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨r,s,a,b,he⟩ := germ h hn hi hu hb hp ht
  exact ⟨r,s,a,b,(hu.spatial_analytic h.dom hi t ht).eqOn_of_preconnected_of_eventuallyEq
    (slice_analytic h r s a b) hc hp he⟩

lemma slice_lap (h : Data B f g μ) (hp : p ∈ B) (r s a b : ℝ) :
    laplacian (slice f g r s a b) p = μ * slice f g 0 0 a b p := by
  let z := pair f g p
  have hf := form_analytic r s a b z
  have hg := (show AnalyticAt ℝ (fun _ : Labels => μ) z from analyticAt_const).mul
    (form_analytic 0 0 a b z)
  have he : Bivariate.atPoint hg = Bivariate.scalar z μ * evolution (Bivariate.atPoint hf) := by
    rw [show Bivariate.atPoint hf = modes z r s a b from rfl,project_modes]
    change Bivariate.scalar z μ * modes z 0 0 a b = _
    simp [modes,show Bivariate.scalar z 0 = 0 from rfl]
  have hm := ((evolution_eq hf hg).mp he).self_of_nhds
  have hc := ((constraint_eq hf).mp (all_modes _ _ _ _ _)).self_of_nhds
  obtain ⟨k,hk⟩ := h.image _ hp
  have hl := h.expression hp hf.contDiffAt (a := slice f g r s a b) EventuallyEq.rfl hk
  change laplacian (slice f g r s a b) p = LineChart.reduce (base μ) (flow μ) (form r s a b) z +
    k * LineChart.transverse symbol (flow 1) (form r s a b) z at hl
  rw [hl,hc,Pi.zero_apply,mul_zero,add_zero]
  exact hm.symm

end Changing
end Heat.Flows
