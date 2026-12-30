module

public import Heat.Flows.SplitPrimitive

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}


/-- The derivative prescription uses no rectangularity assumption.
On each small horizontal line the antiderivative has the same increments
as the full profile, with a neighbourhood independent of time. -/
structure Horizontal (U : Set Labels) (I : Set ℝ) (F : Profile) (V : ℝ → ℝ → ℝ) : Prop where
  opened : IsOpen U
  connected : IsPreconnected U
  interval : IsOpen I
  good : Good U I F
  slope : ∀ t ∈ I, ∀ x ∈ proj 0 U, ∀ z ∈ U, x = z 0 →
    HasDerivAt (V t) (step e₁ (F t) z) x

namespace Horizontal

lemma local_increment (h : Horizontal U I F V) (hz : z ∈ U) :
    ∀ᶠ y in 𝓝 (z 0), Function.update z 0 y ∈ U ∧
      ∀ t ∈ I, V t y - V t (z 0) = F t (Function.update z 0 y) - F t z := by
  obtain ⟨J,ho,hc,hm,hj⟩ := patch h.opened hz 0
  have he := hj.self_of_nhds.2
  filter_upwards [ho.mem_nhds hm] with y hy
  refine ⟨he y hy,?_⟩
  intro t ht
  have hd (x) (hx : x ∈ J) : HasDerivAt (fun r => V t r - F t (Function.update z 0 r)) 0 x := by
    have hq : x ∈ proj 0 U := ⟨_,he x hx,Function.update_self ..⟩
    have hs := h.slope t ht x hq _ (he x hx) (by simp)
    have hf := (h.good.spatial t ht _ (he x hx)).differentiableAt
    have ha := hf.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_update z 0 x)
    rw [←first_axis] at hs
    exact (hs.sub ha).congr_deriv (sub_self _)
  have h₁ := constant_on_interval ho hc hd y hy _ hm
  rw [Function.update_eq_self] at h₁
  linarith

lemma increments (h : Horizontal U I F V) (ht : t ∈ I) (hr : r ∈ proj 0 U) (hs : s ∈ proj 0 U) :
    ContDiffAt ℝ ∞ (fun τ => V τ s - V τ r) t := by
  let R : ℝ → ℝ → Prop := fun x y => ContDiffAt ℝ ∞ (fun τ => V τ y - V τ x) t
  have hc : IsPreconnected (proj 0 U) := h.connected.image (pick 0) (continuous_apply 0).continuousOn
  refine hc.induction₂ R ?_ ?_ ?_ hr hs
  · rintro _ ⟨z,hz,rfl⟩
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [h.local_increment hz] with y hy
    exact ((h.good.time ht hy.1).sub (h.good.time ht hz)).congr_of_eventuallyEq
      ((h.interval.eventually_mem ht).mono fun _ hτ => hy.2 _ hτ)
  · intro x y z _ _ _ hxy hyz
    unfold R at *
    apply (hyz.add hxy).congr_of_eventuallyEq
    filter_upwards with τ
    ring
  intro x y _ _ hxy
  unfold R at *
  apply hxy.neg.congr_of_eventuallyEq
  filter_upwards with τ
  simp

end Horizontal

end Split
end Heat.Flows
