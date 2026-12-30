module

public import Heat.Flows.SurfaceModel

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

lemma Fixed.balance (h : Fixed B a b g w) (hx : x ∈ B)
    (he : ∀ᶠ y in 𝓝 x, P (pair a b y) * rate a b w y + Q (pair a b y) = 0) :
    P (pair a b x) = 0 ∧ Q (pair a b x) = 0 := by
  have hh : ∀ᶠ y in 𝓝 x, a y = a x → b y = b x →
      P (pair a b x) * w (a x) * width b y + Q (pair a b x) = 0 := by
    filter_upwards [he] with y hy ha hb
    rw [rate,pair_eq_iff.mpr ⟨ha,hb⟩,ha,← mul_assoc] at hy
    exact hy
  obtain ⟨hp,hq⟩ := h.compare hx hh
  exact ⟨(mul_eq_zero.mp hp).resolve_right (h.nonzero _ hx),hq⟩

lemma Fixed.unique (h : Fixed B a b g w) (hx : x ∈ B)
    (hm : Model a b w x P Q) (hn : Model a b w x R T) :
    P (pair a b x) = R (pair a b x) ∧ Q (pair a b x) = T (pair a b x) := by
  have he := hm.2.2.symm.trans hn.2.2
  have hh : ∀ᶠ y in 𝓝 x, (P-R) (pair a b y) * rate a b w y + (Q-T) (pair a b y) = 0 := by
    filter_upwards [he] with y hy
    simp only [Pi.sub_apply,sub_mul]
    linear_combination hy
  obtain ⟨hp,hq⟩ := h.balance hx hh
  exact ⟨sub_eq_zero.mp hp,sub_eq_zero.mp hq⟩

lemma Fixed.diff (h : Fixed B a b g w) (hx : x ∈ B) (hm : Model a b w x P Q) :
    step e₁ P (pair a b x) * rate a b w x + step e₁ Q (pair a b x) = 0 := by
  have ha := h.first _ hx
  have hb := h.second _ hx
  have hd := pair_diff ha.differentiableAt hb.differentiableAt
  have hp := hm.1.differentiableAt.comp x hd
  have hq := hm.2.1.differentiableAt.comp x hd
  have hw : DifferentiableAt ℝ (rate a b w) x :=
    ((h.weight _ (mem_image_of_mem a hx)).differentiableAt.comp x ha.differentiableAt).mul
      (anaDot (anaGrad hb) (anaGrad hb)).differentiableAt
  have he : bend a b w =ᶠ[𝓝 x] (P ∘ pair a b) * rate a b w + (Q ∘ pair a b) := hm.2.2
  have hl := h.flat₂ _ hx
  rw [he.fderiv_eq,fderiv_add (hp.mul hw) hq,fderiv_mul hp hw] at hl
  change P (pair a b x) * fderiv ℝ (rate a b w) x (gradient a x) +
    rate a b w x * fderiv ℝ (P ∘ pair a b) x (gradient a x) +
    fderiv ℝ (Q ∘ pair a b) x (gradient a x) = 0 at hl
  rw [h.flat₁ _ hx,mul_zero,zero_add,h.normal hx hm.1,h.normal hx hm.2.1,mul_comm] at hl
  exact hl

lemma Model.near (h : Frame B a b g) (hx : x ∈ B) (hm : Model a b w x P Q) :
    ∀ᶠ y in 𝓝 x, Model a b w y P Q := by
  have hc := pair_continuous (h.first _ hx).continuousAt (h.second _ hx).continuousAt
  filter_upwards [hc.eventually hm.1.eventually_analyticAt,hc.eventually hm.2.1.eventually_analyticAt,
    eventually_eventually_nhds.mpr hm.2.2] with y hp hq he
  exact ⟨hp,hq,he⟩

lemma Fixed.parallel (h : Fixed B a b g w) (hx : x ∈ B) (hm : Model a b w x P Q) :
    step e₁ P (pair a b x) = 0 ∧ step e₁ Q (pair a b x) = 0 := by
  apply h.balance hx
  filter_upwards [h.dom.mem_nhds hx,hm.near h.toFrame hx] with y hy hmy
  exact h.diff hy hmy

end Surface
end Transnormal
end Heat.Flows
