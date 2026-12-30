module

public import Heat.Flows.ObliqueTravel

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

structure Row where
  scale : ℝ
  m : ℝ → ℝ
  n : ℝ → ℝ

def slice (C D : Labels → ℝ) (t : ℝ) : Row :=
  ⟨t^2,fun h => C ![t,h],fun h => t^2 * D ![t,h]⟩

def Holds (R : Row) (b : Scalar) (x : Point) :=
  circle b x + R.scale * axial b x =
    R.m (b x) * (angularSq b x + R.scale * verticalSq b x) + R.n (b x)

structure Valid (R : Row) (b : Scalar) (x : Point) : Prop where
  left : AnalyticAt ℝ R.m (b x)
  right : AnalyticAt ℝ R.n (b x)
  law : ∀ᶠ y in 𝓝 x, Holds R b y

lemma place (t s : ℝ) : Function.update ![t,s] 0 = fun z : ℝ => ![z,s] := by
  funext z i
  fin_cases i <;> simp

lemma vertical_analytic (t s : ℝ) : AnalyticAt ℝ (fun z : ℝ => (![t,z] : Labels)) s := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  exact analyticAt_id

lemma Drift.near (h : Drift B b C D) (hx : x ∈ B) :
    ∀ᶠ t in 𝓝 (r x), 0 < t ∧ Valid (slice C D t) b x := by
  have hp := mem_image_of_mem (pair r b) hx
  have hc : ContinuousAt (fun z => (![z,b x] : Labels)) (r x) := by
    rw [← place (r x)]
    exact (update_analytic _ _ _).continuousAt
  filter_upwards [Ioi_mem_nhds (h.positive _ hx),h.slices hx,
    hc.eventually (h.speedAnalytic _ hp).eventually_analyticAt,
    hc.eventually (h.restAnalytic _ hp).eventually_analyticAt] with t ht he hm hn
  exact ⟨ht,hm.comp (f := fun z : ℝ => (![t,z] : Labels)) (vertical_analytic t (b x)),analyticAt_const.mul
    (hn.comp (f := fun z : ℝ => (![t,z] : Labels)) (vertical_analytic t (b x))),he⟩

lemma first_deriv (h : AnalyticAt ℝ C ![s,t]) :
    HasDerivAt (fun z => C ![z,t]) (step e₁ C ![s,t]) s := by
  have he : HasDerivAt (fun z => (![z,t] : Labels)) e₁ s := by
    rw [← place s,← first_axis]
    exact hasDerivAt_update _ _ _
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt s he

lemma different {P : ℝ → Prop} (hd : HasDerivAt c α s) (ha : α ≠ 0) (hh : ∀ᶠ t in 𝓝 s, P t) :
    ∃ t, P t ∧ c s ≠ c t := by
  by_contra! hv
  have he : c =ᶠ[𝓝 s] fun _ => c s := hh.mono fun t ht => (hv t ht).symm
  exact ha (hd.unique ((hasDerivAt_const s (c s)).congr_of_eventuallyEq he))

end Oblique
end Circular
end Transnormal
end Heat.Flows
