module

public import Heat.Flows.CircularNormalize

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

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

def sectionAt (s : ℝ) (p : Labels) : Point := ![s*cos (p 0),s*sin (p 0),p 1]

lemma section_analytic (s : ℝ) (p : Labels) : AnalyticAt ℝ (sectionAt s) p := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [sectionAt] <;> fun_prop

lemma section_id (h : Polar.Branch B θ) (hx : x ∈ B) :
    sectionAt (r x) (pair θ z₀ x) = x := by
  change ![r x*cos (θ x),r x*sin (θ x),x 2] = x
  rw [h.x _ hx,h.y _ hx]
  funext i
  fin_cases i <;> rfl

lemma section_move (h : Polar.Branch B θ) (hy : y ∈ B) (s : ℝ) :
    sectionAt s (pair θ z₀ y) = move (s/r y) y := by
  have hp := h.away _ hy
  apply three_coords
  · change s*cos (θ y) = s/r y * y 0
    rw [← h.x _ hy]
    field_simp
  · change s*sin (θ y) = s/r y * y 1
    rw [← h.y _ hy]
    field_simp
  exact (one_mul _).symm

lemma Patch.profile (h : Patch B b) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    ∃ F : Labels → ℝ, AnalyticAt ℝ F (pair θ z₀ x) ∧ b =ᶠ[𝓝 x] F ∘ pair θ z₀ := by
  obtain ⟨J,ho,h₁,_,U,hu,h₂,hs,hh⟩ := h.orbit hx
  have hr := h.positive _ hx
  have hm : r x/r x ∈ J := by rwa [div_self hr.ne']
  have hd : ContinuousAt (fun y => r x / r y) x :=
    continuousAt_const.div (h.first _ hx).continuousAt hr.ne'
  have hb := h.second _ (show sectionAt (r x) (pair θ z₀ x) ∈ B by rwa [section_id hg hx])
  refine ⟨b ∘ sectionAt (r x),hb.comp (section_analytic _ _),?_⟩
  filter_upwards [hu.mem_nhds h₂,hd.eventually (ho.eventually_mem hm)] with y hy hk
  simp only [Function.comp_apply,section_move hg (hs hy)]
  exact (hh _ hk _ hy).2.1

lemma z_analytic (x : Point) : AnalyticAt ℝ z₀ x := by
  apply ContDiffAt.analyticAt
  unfold Heat.Weighted.Z
  fun_prop

lemma regular_angle (h : Polar.Branch B θ) (hx : x ∈ B) : regular θ z₀ x := by
  have hr := h.away _ hx
  have hn : gradient θ x ≠ 0 := by
    intro e
    have hh := h.norm hx
    rw [e,zero_dotProduct] at hh
    exact (by positivity : 0 < 1/(r x)^2).ne hh
  intro hc
  obtain ⟨t,ht⟩ := Heat.Helmholtz.parallel hc hn
  rw [z_grad,h.grad hx] at ht
  have he := congrFun ht 2
  simp at he

end Circular
end Transnormal
end Heat.Flows
