module

public import Heat.Flows.CircularMove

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

def axial (b : Scalar) := coordinate 2 (coordinate 2 b)
def circle (b : Scalar) (x : Point) := r x ^ 2 * (laplacian b x - axial b x)

lemma second (i : Fin 3) (hf : AnalyticAt ℝ b (move k x)) (he : b =ᶠ[𝓝 x] b ∘ move k) :
    coordinate i (coordinate i b) x =
      weights k i ^ 2 * coordinate i (coordinate i b) (move k x) := by
  have hv : coordinate i b =ᶠ[𝓝 x] fun y => weights k i * coordinate i b (move k y) := by
    filter_upwards [eventually_eventually_nhds.mpr he,(move_cont k x).eventually
      hf.eventually_analyticAt] with y hy ht
    exact (coord_congr hy i).trans (move_coord i ht)
  have hh : AnalyticAt ℝ (coordinate i b) (move k x) := anaCoord (anaGrad hf) i
  have hu : coordinate i (fun y => weights k i * coordinate i b (move k y)) x =
      weights k i * coordinate i (coordinate i b ∘ move k) x := by
    unfold coordinate
    rw [deriv_const_mul_field]
    rfl
  rw [coord_congr hv i,hu,move_coord i hh,← mul_assoc,sq]

lemma invariant (hk : 0 < k) (hf : AnalyticAt ℝ b (move k x)) (he : b =ᶠ[𝓝 x] b ∘ move k) :
    b x = b (move k x) ∧ axial b x = axial b (move k x) ∧ circle b x = circle b (move k x) := by
  refine ⟨he.self_of_nhds,by simpa [weights,axial] using second 2 hf he,?_⟩
  simp only [circle,laplacian,axial,Pi.add_apply,add_sub_cancel_right,scaled hk]
  rw [second 0 hf he,second 1 hf he]
  simp only [weights,cons_val]
  ring

lemma axial_analytic (hb : AnalyticAt ℝ b x) : AnalyticAt ℝ (axial b) x :=
  anaCoord (anaGrad (anaCoord (anaGrad hb) 2)) 2

lemma circle_analytic (hr : 0 < r x) (hb : AnalyticAt ℝ b x) : AnalyticAt ℝ (circle b) x :=
  ((Polar.radial_analytic hr).pow 2).mul ((Snapshot.analytic_lap hb).sub (axial_analytic hb))

lemma lap (hr : 0 < r x) (b : Scalar) :
    laplacian b x = circle b x / r x^2 + axial b x := by
  rw [circle,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne'),sub_add_cancel]

end Circular
end Transnormal
end Heat.Flows
