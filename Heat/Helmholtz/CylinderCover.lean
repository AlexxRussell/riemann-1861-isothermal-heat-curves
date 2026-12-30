module

public import Heat.Helmholtz.CylinderPlane

@[expose] public section

/-! Unique shear coordinates and the scalar PDE describe the fixed-direction branch in either ordering. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {s : Spec} {B U : Set Point} {a b c r : Scalar} {G : ℝ → ℝ} {x : Point} {μ ν σ k d : ℝ}

structure Charts (B : Set Point) (a b c : Scalar) (s : Spec) : Prop where
  coefficient : Coefficient B a b c s.k s.d
  covers : ∀ x ∈ B, regular a b x ∨ regular c b x
  primary : s.Refined B a b c
  dual : s.flip.Refined B c b a

def Sheared (B : Set Point) (a b c : Scalar) (μ ν σ : ℝ) : Prop :=
  ∃! p : ℝ × ℝ, Charts B a b c ⟨μ,ν,σ,p.1,p.2⟩

lemma active_swap (ha : Active B a b) : Active B b a := by
  obtain ⟨x,hx,hr⟩ := ha
  exact ⟨x,hx,regular_swap hr⟩

lemma upgrade (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : ¬ Constant B c) (hm : ¬ Constant B a) (ha : Active B a c)
    (he : Parametrized B a b c μ ν σ) : Sheared B a b c μ ν σ := by
  obtain ⟨p,hp,hu⟩ := he
  refine ⟨p,⟨hp.coefficient,hp.covers,refine_chart h ho hc hn ha hp.primary,
    refine_chart (swapTriple (rotateTriple h)) ho hc hm (active_swap ha) hp.dual⟩,?_⟩
  intro q hq
  exact hu q (atlas h ho hq.coefficient)

theorem forward (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) (hf : Fiber.Singular.FixedNormal B a b)
    (hz : ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0) :
    Sheared B a b c μ ν σ ∨ Sheared B b a c ν μ σ := by
  rcases fixed_atlas h ho hc hr hf hz with he | he
  · exact Or.inl (upgrade h ho hc hr.1.2.2 hr.1.1 (active_swap hr.2.1.2.2) he)
  exact Or.inr (upgrade (swapTriple h) ho hc hr.1.2.2 hr.1.2.1 hr.2.1.2.1 he)

lemma Charts.normal (h : Triple B a b c s.μ s.ν s.σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : ¬ Constant B c) (ha : Active B a c) (hp : Active B a b) (he : Charts B a b c s) :
    ∀ y ∈ B, wedge a b y = wedge a b y 0 • direction s.k := by
  obtain ⟨x,hx,hr⟩ := hp
  have ht := anaTangent (Reg.eigen_analytic ho h.first _ hx) (Reg.eigen_analytic ho h.second _ hx)
  have hh : ∀ᶠ y in 𝓝 x, y ∈ B ∧ regular a b y :=
    (ho.eventually_mem hx).and (ht.continuousAt.eventually_ne hr)
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp hh
  have hs : Metric.ball x δ ⊆ B := fun _ hy => (hu hy).1
  have hg : ∀ y ∈ Metric.ball x δ, regular a b y := fun _ hy => (hu hy).2
  obtain ⟨G,hG,_⟩ := he.primary _ Metric.isOpen_ball (convex_ball _ _).isPreconnected hs hg
  have hk : Region s B (Metric.ball x δ) a b c G :=
    ⟨h,ho,hc,hn,ha,Metric.isOpen_ball,hs,hg,hG⟩
  exact hk.global ⟨x,Metric.mem_ball_self hδ⟩

end Heat.Helmholtz.Cylinder
