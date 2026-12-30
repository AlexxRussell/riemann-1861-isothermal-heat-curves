module

public import Heat.Flows.SurfaceFrame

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

namespace Surface
variable {g w c d : ℝ → ℝ} {P Q R T : Labels → ℝ} {y : Point}
open Heat.Helmholtz.Fiber.Envelope

def rate (a b : Scalar) (w : ℝ → ℝ) (y : Point) := w (a y) * width b y
def bend (a b : Scalar) (w : ℝ → ℝ) (y : Point) := w (a y) * laplacian b y

/-- The two angular quantities are independent of normal displacement. -/
structure Fixed (B : Set Point) (a b : Scalar) (g w : ℝ → ℝ) : Prop extends Frame B a b g where
  weight : AnalyticOnNhd ℝ w (a '' B)
  nonzero : ∀ y ∈ B, w (a y) ≠ 0
  flat₁ : ∀ y ∈ B, fderiv ℝ (rate a b w) y (gradient a y) = 0
  flat₂ : ∀ y ∈ B, fderiv ℝ (bend a b w) y (gradient a y) = 0

def Model (a b : Scalar) (w : ℝ → ℝ) (x : Point) (P Q : Labels → ℝ) : Prop :=
  AnalyticAt ℝ P (pair a b x) ∧ AnalyticAt ℝ Q (pair a b x) ∧
    bend a b w =ᶠ[𝓝 x] fun y => P (pair a b y) * rate a b w y + Q (pair a b y)

lemma Frame.test (h : Frame B a b g) (hu : Snapshot.System B I a b u) (hx : x ∈ B) :
    ∃ F G : Labels → ℝ, AnalyticAt ℝ F (pair a b x) ∧ AnalyticAt ℝ G (pair a b x) ∧
      step e₂ F (pair a b x) ≠ 0 ∧ laplacian (F ∘ pair a b) =ᶠ[𝓝 x] G ∘ pair a b := by
  have hn : gradient a x ≠ 0 := by
    intro he
    have hw := h.unit x hx
    rw [he,zero_dotProduct] at hw
    exact zero_ne_one hw
  obtain ⟨t,ht,h₀⟩ : ∃ t ∈ I, ¬∃ r : ℝ, gradient (u t) x = r • gradient a x := by
    by_contra! hh
    exact no_span_line hn hh (hu.spans _ hx)
  have ha := h.first _ hx
  have hb := h.second _ hx
  have hv := hu.analytic t ht x hx
  obtain ⟨F,hf,he⟩ := analytic_factor h.dom hx ha hb (h.reg _ hx) hv (hu.basic _ ht)
  obtain ⟨G,hg,hh⟩ := analytic_factor h.dom hx ha hb (h.reg _ hx)
    (Snapshot.analytic_lap hv) (hu.basic_lap ht)
  refine ⟨F,G,hf,hg,fun hz => h₀ ⟨step e₁ F (pair a b x),?_⟩,?_⟩
  · rw [grad_congr he,grad_chain ha.differentiableAt hb.differentiableAt hf.differentiableAt]
    unfold step at *
    rw [hz,zero_smul,add_zero]
  filter_upwards [eventually_eventually_nhds.mpr he,hh] with y hh₁ hh₂
  exact (lap_congr hh₁).symm.trans hh₂

lemma Frame.evaluate (h : Frame B a b g) (hx : x ∈ B) (hf : AnalyticAt ℝ F (pair a b x)) :
    laplacian (F ∘ pair a b) x =
      step e₁ (step e₁ F) (pair a b x) + step e₂ (step e₂ F) (pair a b x) * width b x +
        g (a x) * step e₁ F (pair a b x) + laplacian b x * step e₂ F (pair a b x) := by
  rw [lap_chain (h.first _ hx).contDiffAt (h.second _ hx).contDiffAt hf.contDiffAt,
    normal_steps hf,Heat.Flows.drift,show pair (laplacian a) (laplacian b) x =
      ![laplacian a x,laplacian b x] from rfl,linear_eval,gram,h.unit _ hx,
    h.perpendicular _ hx,h.drift _ hx]
  simp only [dot₃,cons_val,width,step]
  ring

lemma Fixed.model (h : Fixed B a b g w) (hu : Snapshot.System B I a b u) (hx : x ∈ B) :
    ∃ P Q, Model a b w x P Q := by
  obtain ⟨F,G,hf,hg,hn,he⟩ := h.test hu hx
  refine ⟨fun q => -step e₂ (step e₂ F) q / step e₂ F q,
    fun q => w (q 0) * (G q - step e₁ (step e₁ F) q - g (q 0)*step e₁ F q) / step e₂ F q,
    ((step_analytic (step_analytic hf _) _).neg.div (step_analytic hf _) hn),?_,?_⟩
  · have hw := analytic_scalar (z := pair a b x) 0 (h.weight _ (mem_image_of_mem a hx))
    have hl := analytic_scalar (z := pair a b x) 0 (h.analytic _ (mem_image_of_mem a hx))
    exact (hw.mul ((hg.sub (step_analytic (step_analytic hf _) _)).sub
      (hl.mul (step_analytic hf _)))).div (step_analytic hf _) hn
  have hc := pair_continuous (h.first _ hx).continuousAt (h.second _ hx).continuousAt
  filter_upwards [h.dom.mem_nhds hx,hc.eventually hf.eventually_analyticAt,
    hc.eventually ((step_analytic hf e₂).continuousAt.eventually_ne hn),he] with y hy hf' hn' he'
  change laplacian (F ∘ pair a b) y = G (pair a b y) at he'
  rw [← he',h.evaluate hy hf']
  change w (a y) * laplacian b y = _ * (w (a y) * width b y) + w (a y) * (_ - _ - g (a y)*_) / _
  field_simp
  ring

end Surface
end Transnormal
end Heat.Flows
