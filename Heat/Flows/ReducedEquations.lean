module

public import Heat.Flows.ReducedRepresentation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

namespace Patch

lemma equations (h : Patch B U E a b A H W V) (hx : x ∈ U) (v : core ho E)
    (hf : AnalyticAt ℝ F (pair a b x)) (he : extend B v =ᶠ[𝓝 x] F ∘ pair a b)
    (hg : AnalyticAt ℝ G (pair a b x))
    (hk : extend B (generator ho E v) =ᶠ[𝓝 x] G ∘ pair a b)
    (hn : ∀ᶠ z in 𝓝 (pair a b x), H z 2 ≠ 0)
    (hd : Analytic (normalized H V) (pair a b x))
    (hl : Analytic (evolution A W (normalized H V)) (pair a b x)) :
    ((normalized H V).coeff (pair a b x)).transverse (Bivariate.atPoint hf) = 0 ∧
    Bivariate.atPoint hg = ((evolution A W (normalized H V)).coeff (pair a b x)).op
      (Bivariate.atPoint hf) := by
  obtain ⟨hd',hl'⟩ := h.recurrence hx v hf he hk
  have hr : ∀ᶠ z in 𝓝 (pair a b x), (normalized H V).eval F z + step e₂ (step e₂ F) z = 0 := by
    filter_upwards [hf.eventually_analyticAt,hn,hd'] with z hz hz' hd''
    exact normal_eq hz hz' hd''
  refine ⟨hd.transverse hf hr,hl.law hf hg (hl'.trans ?_)⟩
  filter_upwards [hf.eventually_analyticAt,hr] with z hz hz'
  exact evolve_eq hz hz'

end Patch

end Reduced
end Heat.Flows
