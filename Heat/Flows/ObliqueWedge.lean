module

public import Heat.Flows.ObliquePlacement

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

/-- The equation for the transverse direction, with denominators removed.
It is analytic even at a hypothetical common zero of the two coordinates. -/
def aligned (R : Placement) (b : Scalar) (x : Point) :=
  R.lat x • Heat.Helmholtz.tangent b R.rise x = R.rise x • Heat.Helmholtz.tangent b R.lat x

lemma to_rise (R : Placement) (hx : 0 < r x) (he : s * R.side x = R.z x) :
    s * R.lat x = R.rise x := by
  have hh : s * (R.lat x / r x) = R.z x := he
  rw [← mul_div_assoc,div_eq_iff hx.ne'] at hh
  rw [hh,mul_comm,Placement.rise]

lemma local_alignment (hb : AnalyticAt ℝ b x) (hh : AnalyticAt ℝ H (b x))
    (he : (fun y => H (b y) * R.lat y) =ᶠ[𝓝 x] R.rise) : aligned R b x := by
  have ha := grad_congr he
  change gradient (fun y => (H ∘ b) y * R.lat y) x = gradient R.rise x at ha
  rw [grad_mul (hh.comp hb).differentiableAt (R.lat_analytic x).differentiableAt,
    grad_scalar hb.differentiableAt hh.differentiableAt] at ha
  rw [aligned,Heat.Helmholtz.tangent,Heat.Helmholtz.tangent,← ha,← he.self_of_nhds,map_add,map_smul,map_smul,
    cross_self,smul_zero,smul_zero,zero_add,map_smul,smul_smul]
  simp only [Function.comp_apply,mul_comm]

lemma continue_alignment (h : Patch B b) (hc : IsPreconnected B) (hx : x ∈ B)
    (hh : AnalyticAt ℝ H (b x)) (he : ∀ᶠ y in 𝓝 x, H (b y) * R.side y = R.z y) :
    ∀ y ∈ B, aligned R b y := by
  have hg : (fun y => H (b y) * R.lat y) =ᶠ[𝓝 x] R.rise := by
    filter_upwards [he,h.dom.eventually_mem hx] with y hv hy
    exact to_rise R (h.positive _ hy) hv
  have ha : AnalyticOnNhd ℝ (fun y => R.lat y • Heat.Helmholtz.tangent b R.rise y) B :=
    fun _ hy => anaSmul (R.lat_analytic _) (anaTangent (h.second _ hy)
      (R.rise_analytic (h.positive _ hy)))
  have hd : AnalyticOnNhd ℝ (fun y => R.rise y • Heat.Helmholtz.tangent b R.lat y) B :=
    fun _ hy => anaSmul (R.rise_analytic (h.positive _ hy))
      (anaTangent (h.second _ hy) (R.lat_analytic _))
  refine fun _ hy => ha.eqOn_of_preconnected_of_eventuallyEq hd hc hx ?_ hy
  filter_upwards [h.dom.eventually_mem hx,(h.second _ hx).continuousAt.eventually
    hh.eventually_analyticAt,eventually_eventually_nhds.mpr hg] with y hy hu hv
  exact local_alignment (h.second _ hy) hu hv

end Oblique
end Circular
end Transnormal
end Heat.Flows
