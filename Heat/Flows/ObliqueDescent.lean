module

public import Heat.Flows.ObliqueSigned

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

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

lemma local_descent (h : Patch B b) (hx : x ∈ B) (hn : R.side x ≠ 0)
    (hh : AnalyticAt ℝ H (b x)) (he : ∀ᶠ y in 𝓝 x, H (b y) * R.side y = R.z y) :
    LocalProfile b R.sine x ∧ LocalProfile b R.cosine x := by
  have hl : R.lat x ≠ 0 := fun hz => hn (by
    change R.lat x / r x = 0
    rw [hz,zero_div])
  obtain ⟨ε,hε⟩ := sign_choice (R.lat_analytic x).continuousAt hl
  have hf : AnalyticAt ℝ (fun v => ε * sectionS H v) (b x) :=
    analyticAt_const.mul (sectionS_analytic hh)
  have ha : ∀ᶠ y in 𝓝 x, R.sine y = ε * sectionS H (b y) ∧
      R.cosine y = H (b y) * (ε * sectionS H (b y)) := by
    filter_upwards [he,h.dom.eventually_mem hx,hε] with y hu hy hv
    exact signed_direction (H := H) (b := b) (to_rise R (h.positive _ hy) hu) hv.1 hv.2
  exact ⟨⟨_,hf,ha.mono fun _ hy => hy.1⟩,⟨_,hh.mul hf,ha.mono fun _ hy => hy.2⟩⟩

lemma propagate_factor (h : Patch B b) (hc : IsPreconnected B) (hx : x ∈ B)
    (ha : AnalyticOnNhd ℝ f B) (hl : LocalProfile b f x) :
    ∃ P : ℝ → ℝ, AnalyticOnNhd ℝ P (b '' B) ∧ ∀ y ∈ B, f y = P (b y) := by
  have hb (y) (hy : y ∈ B) : gradient b y ≠ 0 := by
    intro hk
    exact h.reg _ hy (by rw [hk,map_zero])
  apply factor_scalar h.dom hc h.second hb ha
  have ht : AnalyticOnNhd ℝ (Heat.Helmholtz.tangent b f) B := fun _ hy => anaTangent (h.second _ hy) (ha _ hy)
  have hz : AnalyticOnNhd ℝ (fun _ : Point => (0 : Point)) B := fun _ _ => analyticAt_const
  refine fun _ hy => ht.eqOn_of_preconnected_of_eventuallyEq hz hc hx ?_ hy
  obtain ⟨H,hh,he⟩ := hl
  filter_upwards [h.dom.eventually_mem hx,(h.second _ hx).continuousAt.eventually
    hh.eventually_analyticAt,eventually_eventually_nhds.mpr he] with y hy hu hv
  change f =ᶠ[𝓝 y] H ∘ b at hv
  rw [Heat.Helmholtz.tangent,grad_congr hv,grad_scalar (h.second _ hy).differentiableAt hu.differentiableAt,
    map_smul,cross_self,smul_zero]

end Oblique
end Circular
end Transnormal
end Heat.Flows
