module

public import Heat.Helmholtz.CylinderDirection

@[expose] public section

/-! The fixed singular normal of an ordinary rank-three Gram plane produces a fixed chart in one of two orderings. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


open Fiber
open Fiber.Singular
variable {B : Set Point} {x : Point} {a b c : Scalar} {μ ν σ : ℝ}

lemma access_direction (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : pairRank B a b = 3) (hn : ¬ Constant B c) (ha : Active B a c)
    (hw : ∃ y ∈ B, wedge a b y 0 ≠ 0)
    (hz : ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0)
    (r : ℝ) (he : ∀ y ∈ B, wedge a b y 1 = r*wedge a b y 0) :
    ∃ x ∈ B, FixedAt a b c (r/2) x := by
  obtain ⟨x,hx,_,N,A,F,hp,hF⟩ := Singular.access h ho hc hr hn ha hw
  have hs := Singular.chart hp.chart ((ho.eventually_mem hx).mono hz)
  have hr' : ∀ᶠ q in 𝓝 (pair a b x), tiltOf N q = r/2 := by
    apply hp.chart.toSubmersion.recover
    filter_upwards [hp.chart.near,ho.eventually_mem hx] with y hy hy'
    rw [tiltOf,hy.direction_eq,Pi.smul_apply,smul_eq_mul,he y hy',mul_left_comm,
      inv_mul_cancel₀ hy.pivot,mul_one]
  refine ⟨x,hx,hp.chart.reg,F,hp.analytic,hp.represents,hF,?_⟩
  filter_upwards [hp.equation,hs.shape,hr'] with q hq hq' hr
  rw [hr] at hq'
  exact hq'.symm ▸ hq.1

theorem access (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) (hf : FixedNormal B a b)
    (hz : ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0) :
    (∃ k, ∃ x ∈ B, FixedAt a b c k x) ∨ ∃ x ∈ B, FixedAt b a c 0 x := by
  have hp := (active_rank h ho hc hr.2.1.1).trans hr.2.2
  by_cases hw : ∃ y ∈ B, wedge a b y 0 ≠ 0
  · obtain ⟨r,he⟩ := fixed_ratio hf hw
    obtain ⟨x,hx,hx'⟩ := hr.2.1.2.2
    exact Or.inl ⟨r/2,access_direction h ho hc hp hr.1.2.2 ⟨x,hx,regular_swap hx'⟩ hw hz r he⟩
  obtain ⟨hw',hz',he⟩ := reverse_access (Reg.eigen_analytic ho h.first)
    (Reg.eigen_analytic ho h.second) hp hz hw
  have hp' := (pair_swap h ho hc).symm.trans hp
  right
  simpa using access_direction (swapTriple h) ho hc hp' hr.1.2.2 hr.2.1.2.1 hw' hz' 0 he

end Heat.Helmholtz.Cylinder
