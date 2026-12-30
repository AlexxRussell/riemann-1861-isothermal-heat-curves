module

public import Heat.Flows.SplitColumns
public import Heat.Flows.LineChart
public import Heat.Helmholtz.EnvelopeMoving

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


/-- The varying part of the Gram matrix is confined to the second label.
The other entries and the drift need only depend on the label pair. -/
def vertical (_ : Labels) := Split.last

lemma constraint (hf : AnalyticAt ℝ F p) :
    LineChart.transverse vertical 0 F p = step e₂ (step e₂ F) p := by
  simp only [LineChart.transverse,normal_steps hf,vertical,Split.last,dot₃,cons_val,
    Pi.zero_apply,map_zero,mul_zero,mul_one,zero_add,add_zero]

lemma local_affine (hf : AnalyticAt ℝ F p)
    (he : LineChart.transverse vertical 0 F =ᶠ[𝓝 p] 0) :
    ∃ l m : ℝ → ℝ, AnalyticAt ℝ l (p 0) ∧ AnalyticAt ℝ m (p 0) ∧
      F =ᶠ[𝓝 p] fun q => l (q 0) + q 1 * m (q 0) := by
  obtain ⟨δ,hd,ho⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
  let S := Metric.ball p δ
  have ha : AnalyticOnNhd ℝ F S := fun _ h => (ho h).1
  have hw : Good S univ (fun _ => F) := Good.static ha
  have hz (q) (hq : q ∈ S) : step e₂ (step e₂ F) q = 0 :=
    (constraint (ha _ hq)).symm.trans (ho hq).2
  obtain ⟨l,m,hl,hm,h⟩ := affine_factor Metric.isOpen_ball
    (convex_ball _ _).isPreconnected isOpen_univ hw (fun _ _ => hz)
  have hp := mem_proj 0 (show p ∈ S from Metric.mem_ball_self hd)
  exact ⟨l 0,m 0,hl.spatial 0 (mem_univ _) _ hp,hm.spatial 0 (mem_univ _) _ hp,
    (h 0 (mem_univ _)).eventuallyEq_of_mem (Metric.ball_mem_nhds _ hd)⟩

lemma local_form (h : LineChart B a b A vertical W 0) (hx : x ∈ B)
    (hf : AnalyticAt ℝ f x) (hb : basicOnArcs a b B f)
    (hl : basicOnArcs a b B (laplacian f)) :
    ∃ l m : ℝ → ℝ, AnalyticAt ℝ l (a x) ∧ AnalyticAt ℝ m (a x) ∧
      f =ᶠ[𝓝 x] fun y => l (a y) + b y * m (a y) := by
  obtain ⟨F,hF,he⟩ := analytic_factor h.dom hx (h.first _ hx) (h.second _ hx) (h.reg _ hx) hf hb
  obtain ⟨l,m,hₗ,hₘ,hq⟩ := local_affine hF (h.reduce_germ hx hF he hl).1
  have hc := pair_continuous (h.first _ hx).continuousAt (h.second _ hx).continuousAt
  exact ⟨l,m,hₗ,hₘ,he.trans (hc.eventually hq)⟩

end Transnormal
end Heat.Flows
