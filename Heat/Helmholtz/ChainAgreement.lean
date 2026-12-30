module

public import Heat.Helmholtz.ChainCenter

@[expose] public section

/-! A regular pair and all three differentiated Gram tests are invariant under continuation of a germ. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

variable {A D E : Scalar}

structure Site (U : Set Point) (o : Point) : Prop where
  isOpen : IsOpen U
  connected : IsPreconnected U
  inside : o ∈ U

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {F G : Point → M}

lemma Site.vanish (hu : Site U o) (hf : AnalyticOnNhd ℝ F U) :
    (¬ HasNonzero U F) ↔ F =ᶠ[𝓝 o] 0 := by
  constructor
  · intro hn
    exact (hu.isOpen.eventually_mem hu.inside).mono (zero_on hn)
  intro he
  rintro ⟨x,hx,h⟩
  exact h (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hu.connected hu.inside he hx)

lemma Site.compare (hu : Site U o) (hb : Site B o)
    (hf : AnalyticOnNhd ℝ F U) (hg : AnalyticOnNhd ℝ G B) (he : F =ᶠ[𝓝 o] G) :
    HasNonzero U F ↔ HasNonzero B G := by
  apply not_iff_not.mp
  rw [hu.vanish hf,hb.vanish hg]
  exact ⟨fun h => he.symm.trans h,fun h => he.trans h⟩

lemma Site.constant (hu : Site U o) (hf : AnalyticOnNhd ℝ f U) :
    Constant U f ↔ ∃ t, f =ᶠ[𝓝 o] fun _ => t := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,(hu.isOpen.eventually_mem hu.inside).mono h⟩
  rintro ⟨t,h⟩
  have ht : AnalyticOnNhd ℝ (fun _ : Point => t) U := fun _ _ => analyticAt_const
  exact ⟨t,fun _ hx => hf.eqOn_of_preconnected_of_eventuallyEq ht hu.connected hu.inside h hx⟩

lemma Site.fixed (hu : Site U o) (hb : Site B o) (hf : AnalyticOnNhd ℝ f U)
    (hg : AnalyticOnNhd ℝ g B) (he : f =ᶠ[𝓝 o] g) : Constant U f ↔ Constant B g := by
  rw [hu.constant hf,hb.constant hg]
  exact exists_congr fun _ => ⟨fun h => he.symm.trans h,fun h => he.trans h⟩

lemma tangent_eq (ha : A =ᶠ[𝓝 o] a) (hb : D =ᶠ[𝓝 o] b) :
    tangent A D =ᶠ[𝓝 o] tangent a b := by
  filter_upwards [eventually_eventually_nhds.mpr ha,eventually_eventually_nhds.mpr hb] with x h k
  rw [tangent,tangent,grad_congr h,grad_congr k]

lemma gram_eq (ha : A =ᶠ[𝓝 o] a) (hb : D =ᶠ[𝓝 o] b) : gram A D =ᶠ[𝓝 o] gram a b := by
  filter_upwards [eventually_eventually_nhds.mpr ha,eventually_eventually_nhds.mpr hb] with x h k
  rw [Flows.gram,Flows.gram,grad_congr h,grad_congr k]

lemma Z_eq (ha : A =ᶠ[𝓝 o] a) (hb : D =ᶠ[𝓝 o] b) (he : F =ᶠ[𝓝 o] G) :
    Z A D F =ᶠ[𝓝 o] Z a b G := by
  filter_upwards [tangent_eq ha hb,eventually_eventually_nhds.mpr he] with x h k
  rw [Z,Z,h,EventuallyEq.fderiv_eq k]

end Heat.Helmholtz.Taylor
