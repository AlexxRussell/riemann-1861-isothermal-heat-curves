module

public import Heat.Helmholtz.HessianNormal

@[expose] public section

/-! A single fixed Hessian direction forces a fixed singular Gram normal globally by analytic continuation. -/

noncomputable section
namespace Heat.Helmholtz.Branch
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Bivariate (step step_analytic step_second normal_steps normal_coord discriminant)
open Fiber (PlaneProfile PlaneAtlas)
open Heat.Helmholtz.Invertible (GraphAt Patch)

variable {p : Point} {a b c : Scalar} {F A : Labels → ℝ} {v w z : Labels}
  {B : Set Point} {μ ν σ : ℝ} {N : Labels → Point} {i : Fin 3}


lemma pull_normal (hp : PlaneProfile a b c μ ν σ p i N A F)
    (hi : normal F (pair a b p) i ≠ 0) {P : Point} {j : Fin 3}
    (he : normal F (pair a b p) = normal F (pair a b p) j • P) :
    wedge a b p = wedge a b p j • P := by
  have hh := hp.equation.self_of_nhds.1
  rw [hp.chart.direction_eq,smul_smul] at hh
  apply smul_right_injective Point (mul_ne_zero hi (inv_ne_zero hp.chart.pivot))
  rw [hh,Pi.smul_apply,smul_eq_mul] at he
  simpa only [smul_smul] using he

def SingularFixed (B : Set Point) (a b : Scalar) :=
  Fiber.Singular.FixedNormal B a b ∧ ∀ y ∈ B, discriminant (wedge a b y) = 0

lemma global_fixed (hp : PlaneProfile a b c μ ν σ p i N A F)
    (hc : IsPreconnected B) (hx : p ∈ B)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (hi : normal F (pair a b p) i ≠ 0) {P : Point} {j : Fin 3} (hd : discriminant P = 0)
    (he : ∀ᶠ z in 𝓝 (pair a b p), normal F z = normal F z j • P) :
    SingularFixed B a b := by
  have hw : AnalyticOnNhd ℝ (wedge a b) B := fun _ hy => anaWedge (ha _ hy) (hb _ hy)
  have hv : AnalyticOnNhd ℝ (fun y => wedge a b y j • P) B :=
    fun _ hy => anaSmul (anaCoord (hw _ hy) j) analyticAt_const
  have hf : wedge a b =ᶠ[𝓝 p] fun y => wedge a b y j • P := by
    have ht := hp.chart.toSubmersion.pair_cont
    filter_upwards [hp.near,ht.eventually he,
      ht.eventually ((normal_coord hp.analytic i).continuousAt.eventually_ne hi)]
      with y hy he hi
    exact pull_normal hy hi he
  have hg := hw.eqOn_of_preconnected_of_eventuallyEq hv hc hx hf
  refine ⟨⟨P,fun y hy => ⟨_,hg hy⟩⟩,?_⟩
  intro y hy
  rw [hg hy,Bivariate.discriminant_smul,hd,mul_zero]

end Heat.Helmholtz.Branch
