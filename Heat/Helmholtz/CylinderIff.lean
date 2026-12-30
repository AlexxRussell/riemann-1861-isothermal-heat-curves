module

public import Heat.Helmholtz.CylinderCover

@[expose] public section

/-! A connected rank-three triple has a fixed singular Gram normal exactly when it belongs to one of the two sheared atlases. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {s : Spec} {B U : Set Point} {a b c r : Scalar} {G : ℝ → ℝ} {x : Point} {μ ν σ k d : ℝ}

lemma backward (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : ¬ Constant B c) (ha : Active B a c) (hp : Active B a b) (he : Sheared B a b c μ ν σ) :
    Fiber.Singular.FixedNormal B a b ∧ ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0 := by
  obtain ⟨p,hp',_⟩ := he
  have ht := hp'.normal h ho hc hn ha hp
  refine ⟨⟨direction p.1,fun y hy => ⟨wedge a b y 0,ht y hy⟩⟩,?_⟩
  intro y hy
  rw [ht y hy]
  simp [Bivariate.discriminant,direction]
  ring

theorem fixed_iff (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) :
    (Fiber.Singular.FixedNormal B a b ∧ ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0) ↔
      Sheared B a b c μ ν σ ∨ Sheared B b a c ν μ σ := by
  refine ⟨fun hh => forward h ho hc hr hh.1 hh.2,?_⟩
  rintro (he|he)
  · exact backward h ho hc hr.1.2.2 (active_swap hr.2.1.2.2) hr.2.1.1 he
  obtain ⟨⟨v,hv⟩,hz⟩ := backward (swapTriple h) ho hc hr.1.2.2 hr.2.1.2.1
    (active_swap hr.2.1.1) he
  have hs (y) (hy : y ∈ B) := Fiber.Singular.wedge_swap
    (Reg.eigen_analytic ho h.second y hy) (Reg.eigen_analytic ho h.first y hy)
  constructor
  · refine ⟨![v 2,v 1,v 0],fun y hy => ?_⟩
    obtain ⟨r,he⟩ := hv y hy
    refine ⟨r,?_⟩
    rw [hs y hy,he]
    funext i
    fin_cases i <;> rfl
  intro y hy
  rw [hs y hy]
  simp only [Bivariate.discriminant,Matrix.cons_val]
  unfold Bivariate.discriminant at hz
  linear_combination hz y hy

end Heat.Helmholtz.Cylinder
