module

public import Heat.Flows.TranslationSpeedProjection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz hiding speed
open Heat.Weighted
open Quadratic FiniteHeat
open Moving.Spatial (speed speed_analytic)
open scoped ContDiff

namespace Spatial
variable {B U : Set Point} {p x y o : Point} {ρ δ : ℝ} {a b f g : Scalar}
  {I : Set ℝ} {u : ℝ → Scalar} {k d : ℝ}

structure Change (B : Set Point) (b f : Scalar) (F : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ F (b '' B)
  identity : EqOn f (F ∘ b) B
  derivative : ∀ t ∈ b '' B, deriv F t ≠ 0
  injective : InjOn F (b '' B)

namespace Change
variable {F : ℝ → ℝ} (h : Change B b f F)
include h

lemma grad (ho : IsOpen B) (hb : AnalyticAt ℝ b x) (hx : x ∈ B) :
    gradient f x = deriv F (b x) • gradient b x := by
  rw [grad_congr (h.identity.eventuallyEq_of_mem (ho.mem_nhds hx)),
    grad_scalar hb.differentiableAt (h.analytic _ (mem_image_of_mem _ hx)).differentiableAt]

lemma same (a : Scalar) : Same B a b a f := by
  intro x hx y hy
  rw [h.identity hx,h.identity hy,Function.comp_apply,Function.comp_apply]
  exact and_congr_right' ⟨congrArg F,h.injective (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)⟩

end Change

lemma analytic_change (ho : IsOpen B) (hc : IsPreconnected B)
    (hb : AnalyticOnNhd ℝ b B) (hn : ∀ x ∈ B, gradient b x ≠ 0)
    (hf : AnalyticOnNhd ℝ f B) (hm : ∀ x ∈ B, gradient f x ≠ 0)
    (ht : ∀ x ∈ B, ∃ c : ℝ, gradient f x = c • gradient b x) :
    ∃ F, Change B b f F := by
  obtain ⟨F,hF,he⟩ := Heat.Helmholtz.Fiber.Envelope.factor_scalar ho hc hb hn hf (by
    intro x hx
    change gradient b x ⨯₃ gradient f x = 0
    obtain ⟨c,hh⟩ := ht x hx
    rw [hh,map_smul,cross_self,smul_zero])
  have hq : EqOn f (F ∘ b) B := fun x hx => he x hx
  have hd : ∀ t ∈ b '' B, deriv F t ≠ 0 := by
    rintro _ ⟨x,hx,rfl⟩ h₀
    apply hm x hx
    rw [grad_congr (hq.eventuallyEq_of_mem (ho.mem_nhds hx)),
      grad_scalar (hb _ hx).differentiableAt (hF _ (mem_image_of_mem _ hx)).differentiableAt,
      h₀,zero_smul]
  exact ⟨F,hF,hq,hd,Moving.Spatial.injective (hc.image b hb.continuousOn) hF hd⟩

namespace Axial
variable (H : Axial B a b)
include H

theorem change (hc : IsPreconnected B) (hg : Good B a) :
    ∃ F, Change B b (logarithm a) F := by
  have ha : AnalyticOnNhd ℝ (logarithm a) B :=
    fun _ hx => logarithm_analytic (H.first _ hx) (hg _ hx).1
  apply analytic_change H.dom hc H.second (fun _ hx => H.nonzero hx) ha
    (fun _ hx => (hg _ hx).2)
  exact fun _ hx => H.vertical hx (fun _ hy => (ha _ hy).contDiffAt)
    H.log_basic (H.log_fixed hx (hg _ hx).1)

end Axial

end Spatial
end TranslationODE
end Heat.Flows
