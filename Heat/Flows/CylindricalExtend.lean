module

public import Heat.Flows.CylindricalRelabel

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

variable {P Q : Labels → ℝ} {H : ℝ → ℝ} {o : Point} {ρ : ℝ}
open Heat.Helmholtz.Fiber.Envelope

lemma SplitDrift.extend (hs : SplitDrift U b μ ν η ε) (h : Patch B b) (hc : IsPreconnected B)
    (ho : IsOpen U) (hx : x ∈ U) (hu : U ⊆ B) : SplitDrift B b μ ν η ε := by
  have ha : AnalyticOnNhd ℝ (circle b) B :=
    fun _ hy => circle_analytic (h.positive _ hy) (h.second _ hy)
  have hb : AnalyticOnNhd ℝ (axial b) B := fun _ hy => axial_analytic (h.second _ hy)
  have hg (u v : ℝ) : AnalyticOnNhd ℝ (fun y => u*b y + v) B :=
    fun _ hy => (analyticAt_const.mul (h.second _ hy)).add analyticAt_const
  exact ⟨ha.eqOn_of_preconnected_of_eventuallyEq (hg _ _) hc (hu hx)
      ((ho.eventually_mem hx).mono hs.first),
    hb.eqOn_of_preconnected_of_eventuallyEq (hg _ _) hc (hu hx)
      ((ho.eventually_mem hx).mono hs.second)⟩

end Circular
end Transnormal
end Heat.Flows
