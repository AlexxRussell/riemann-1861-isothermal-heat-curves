module

public import Heat.Flows.TransLocal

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

open Heat.Helmholtz.Fiber.Envelope
variable {l m : ℝ → ℝ}

lemma value_gradient (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hl : AnalyticAt ℝ l (a x)) (hm : AnalyticAt ℝ m (a x))
    (he : f =ᶠ[𝓝 x] fun y => l (a y) + b y * m (a y)) :
    gradient f x = (deriv l (a x) + b x * deriv m (a x)) • gradient a x +
      m (a x) • gradient b x := by
  let G := fun z : Labels => l (z 0) + z 1 * m (z 0)
  have hg : AnalyticAt ℝ G (pair a b x) :=
    (analytic_scalar 0 hl).add ((pick_analytic 1 _).mul (analytic_scalar 0 hm))
  have hs : f =ᶠ[𝓝 x] G ∘ pair a b := he
  have hh := grad_chain ha.differentiableAt hb.differentiableAt hg.differentiableAt
  change gradient _ _ = step e₁ G _ • _ + step e₂ G _ • _ at hh
  obtain ⟨hx,hy⟩ := affine_first (z := pair a b x) hl hm
  unfold G at hh
  rw [hx,hy] at hh
  exact (grad_congr hs).trans hh

lemma projection (h : LineChart B a b A vertical W 0) (hx : x ∈ B) :
    OpenLabel a x := by
  refine ⟨(h.first _ hx).continuousAt,fun P hP => ?_⟩
  exact (open_label 0 (pair a b x)).recover P
    (recover_identity (P := fun q => P (q 0)) (h.first _ hx) (h.second _ hx) (h.reg _ hx) hP)

def slopeOf (a b f : Scalar) := Heat.Helmholtz.Fiber.Envelope.right a b f
def offsetOf (a b f : Scalar) (y : Point) := f y - b y * slopeOf a b f y

lemma local_profiles (h : LineChart B a b A vertical W 0) (hx : x ∈ B)
    (hf : AnalyticAt ℝ f x) (hb : basicOnArcs a b B f)
    (hl : basicOnArcs a b B (laplacian f)) :
    LocalProfile a (offsetOf a b f) x ∧ LocalProfile a (slopeOf a b f) x := by
  obtain ⟨l,m,hₗ,hₘ,he⟩ := local_form h hx hf hb hl
  have hc := (h.first _ hx).continuousAt
  have hs : slopeOf a b f =ᶠ[𝓝 x] m ∘ a := by
    filter_upwards [h.dom.mem_nhds hx,hc.eventually hₗ.eventually_analyticAt,
      hc.eventually hₘ.eventually_analyticAt,eventually_eventually_nhds.mpr he] with y hy h₁ h₂ hh
    exact (coefficients_of (h.reg _ hy) (value_gradient (h.first _ hy) (h.second _ hy)
      h₁ h₂ hh)).2
  refine ⟨⟨l,hₗ,?_⟩,m,hₘ,hs⟩
  filter_upwards [he,hs] with y hy hy'
  rw [offsetOf,hy,hy',Function.comp_apply,Function.comp_apply,add_sub_cancel_right]

end Transnormal
end Heat.Flows
