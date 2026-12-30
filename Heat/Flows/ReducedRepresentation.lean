module

public import Heat.Flows.ReducedPatch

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
variable {x : Point}

theorem realization (h : Patch B U E a b A H W V) (hx : x ∈ U)
    (hc : IsPreconnected B) (ho : IsOpen B) :
    ∃ e : TwoSheet.Model (core ho E) (pair a b x), ∀ v : core ho E, ∃ F : Labels → ℝ,
      ∃ hf : AnalyticAt ℝ F (pair a b x), extend B v =ᶠ[𝓝 x] F ∘ pair a b ∧
        e.expr v = Bivariate.atPoint hf := by
  choose F hf he using fun v : core ho E => h.factor hx v
  refine ⟨⟨fun v => Bivariate.atPoint (hf v),?_,?_,fun v => h.separate hx hc v (hf v) (he v)⟩,
    fun v => ⟨F v,hf v,he v,rfl⟩⟩
  · intro v w
    apply Subtype.ext
    refine Germ.coe_eq.mpr (h.recover hx
      (P := fun z => F (v+w) z = F v z + F w z) ?_)
    have hw : extend B (v.val+w.val) =ᶠ[𝓝 x] F (v+w) ∘ pair a b := he (v+w)
    rw [map_add] at hw
    exact hw.symm.trans ((he v).add (he w))
  · intro c v
    apply Subtype.ext
    refine Germ.coe_eq.mpr (h.recover hx (P := fun z => F (c • v) z = c * F v z) ?_)
    have hv : extend B (c • v.val) =ᶠ[𝓝 x] F (c • v) ∘ pair a b := he (c • v)
    rw [map_smul] at hv
    filter_upwards [hv,he v] with y hy he'
    exact hy.symm.trans (congrArg (c * ·) he')

lemma recurrence (h : Patch B U E a b A H W V) (hx : x ∈ U) (v : core ho E)
    (hf : AnalyticAt ℝ F (pair a b x)) (he : extend B v =ᶠ[𝓝 x] F ∘ pair a b)
    (hg : extend B (generator ho E v) =ᶠ[𝓝 x] G ∘ pair a b) :
    LineChart.transverse H V F =ᶠ[𝓝 (pair a b x)] 0 ∧
    G =ᶠ[𝓝 (pair a b x)] LineChart.reduce A W F := by
  obtain ⟨h₁,h₂⟩ := h.law.reduce_germ hx hf he (h.basic (core_stable v).lap.spatial)
  refine ⟨h₁,h.recover hx (P := fun z => G z = LineChart.reduce A W F z) ?_⟩
  have hv : extend B (generator ho E v) =ᶠ[𝓝 x] laplacian (extend B v) := by
    filter_upwards [ho.mem_nhds (h.sub hx)] with y hy
    exact extend_mem _ hy
  exact hg.symm.trans (hv.trans h₂)
end Patch

end Reduced
end Heat.Flows
