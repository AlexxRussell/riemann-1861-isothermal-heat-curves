module

public import Heat.Flows.SurfacePlane
public import Heat.Flows.SurfaceSphere
public import Heat.Flows.RadialConclusions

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

open RadialModes
variable {q : Point}

lemma fits (hc : InjOn c (b '' B)) (he : Six.Pencil.Fits B a b E) :
    Six.Pencil.Fits B a (c ∘ b) E := by
  constructor
  · intro x hx y hy hxy
    have hh : fibre a (c ∘ b) B x = fibre a b B x := by
      ext z
      refine ⟨fun h => ⟨h.1,h.2.1,hc (mem_image_of_mem b h.1) (mem_image_of_mem b hx) h.2.2⟩,
        fun h => ⟨h.1,h.2.1,congrArg c h.2.2⟩⟩
    change y ∈ connectedComponentIn (fibre a (c ∘ b) B x) x at hxy
    rw [hh] at hxy
    exact he.lower _ hx _ hy hxy
  intro x hx y hy hxy
  obtain ⟨ha,hb⟩ := pair_eq_iff.mp (he.upper _ hx _ hy hxy)
  exact pair_eq_iff.mpr ⟨ha,congrArg c hb⟩

lemma pullback (h : Snapshot.Chart B a b) (hu : Realizes B a (c ∘ b) u) :
    Realizes B a b u := by
  intro I hi ht
  obtain ⟨hv,hf⟩ := hu I hi ht
  have hh (t) (ht : t ∈ I) : basicOnFibres a b B (u t) := by
    intro x hx y hy he
    obtain ⟨ha,hb⟩ := pair_eq_iff.mp he
    exact hf t ht x hx y hy (pair_eq_iff.mpr ⟨ha,congrArg c hb⟩)
  exact ⟨⟨h,hv.conn,hi,hv.heat,fun t hr => on_components (hh t hr),hv.spans⟩,hh⟩

/-- The same conditions select the arc problem on one interval and the
full-fibre problem simultaneously on every nonempty open time set. -/
theorem plane_iff (h : Snapshot.Chart B (height q) b) (hp : IsPreconnected B) (hx : x ∈ B)
    (hq : q ⬝ᵥ q = 1) (hb : AnalyticOnNhd ℝ b B) (ht : ∀ y ∈ B, q ⬝ᵥ gradient b y = 0)
    (hv : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank (height q) b U y = 2)
    (hi : IsOpen I) (hn : I.Nonempty) :
    (∃ u, Snapshot.System B I (height q) b u) ↔
      ∃ (H : ℝ → ℝ) (μ η : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ r ∈ b '' B, 0 < deriv H r) ∧ Plane B (height q) (H ∘ b) μ η := by
  constructor
  · rintro ⟨u,hu⟩
    exact plane hu hx hq hb ht hv
  rintro ⟨H,μ,η,_,_,_,hk⟩
  obtain ⟨v,he⟩ := RadialModes.plane hk hp
  exact ⟨v,(pullback h he I hi hn).1⟩

theorem sphere_iff (h : Snapshot.Chart B (radius q) b) (hp : IsPreconnected B) (hx : x ∈ B)
    (hq : q ∉ B) (hb : AnalyticOnNhd ℝ b B) (ht : ∀ y ∈ B, (y-q) ⬝ᵥ gradient b y = 0)
    (hv : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank (radius q) b U y = 2)
    (hi : IsOpen I) (hn : I.Nonempty) :
    (∃ u, Snapshot.System B I (radius q) b u) ↔
      ∃ (H : ℝ → ℝ) (μ η : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ r ∈ b '' B, 0 < deriv H r) ∧ Sphere B (radius q) (H ∘ b) μ η := by
  constructor
  · rintro ⟨u,hu⟩
    exact sphere hu hx hq hb ht hv
  rintro ⟨H,μ,η,_,_,_,hk⟩
  obtain ⟨v,he⟩ := RadialModes.sphere hk hp
    (fun _ hy => radius_pos (ne_of_mem_of_not_mem hy hq))
  exact ⟨v,(pullback h he I hi hn).1⟩

end Surface
end Transnormal
end Heat.Flows
