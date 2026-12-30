module

public import Heat.Flows.SurfaceAngular
public import Heat.Flows.PolarMetric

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

def weights (k : ℝ) : Point := ![k,k,1]
def move (k : ℝ) (x : Point) : Point := weights k * x
def horizontal (x : Point) : Point := ![x 0,x 1,0]

lemma at_one (x : Point) : move 1 x = x := by
  funext i
  fin_cases i <;> simp [move,weights]

lemma derivative (x : Point) (k : ℝ) :
    HasDerivAt (fun t => move t x) (horizontal x) k := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [move,weights,horizontal] <;> compute_derivative

lemma scaled (hk : 0 < k) (x : Point) : r (move k x) = k * r x := by
  have hs : r (move k x)^2 = (k*r x)^2 := by
    rw [r_sq,mul_pow,r_sq]
    simp only [move,weights,Pi.mul_apply,cons_val]
    ring
  exact (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg hk.le (sqrt_nonneg _))).mp hs

lemma normal (hk : 0 < k) (hx : 0 < r x) :
    horizontal x = r x • gradient r (move k x) := by
  have hp : 0 < r (move k x) := by rw [scaled hk]; exact mul_pos hk hx
  rw [Polar.grad_radius hp,scaled hk]
  funext i
  fin_cases i <;> simp [horizontal,move,weights] <;> field_simp

lemma move_update (k : ℝ) (x : Point) (i : Fin 3) (t : ℝ) :
    move k (Function.update x i t) = Function.update (move k x) i (weights k i * t) := by
  funext j
  by_cases he : j = i
  · subst j; simp [move]
  simp [Function.update_of_ne he,move]

lemma move_cont (k : ℝ) (x : Point) : ContinuousAt (move k) x := by
  unfold move
  exact continuousAt_const.mul continuousAt_id

lemma move_coord (i : Fin 3) (hf : AnalyticAt ℝ f (move k x)) :
    coordinate i (f ∘ move k) x = weights k i * coordinate i f (move k x) := by
  apply coordinate_of_deriv
  simp only [Function.comp_apply,move_update]
  have hh := partial_at' hf.differentiableAt i
  change HasDerivAt _ _ (weights k i*x i) at hh
  exact (hh.comp (x i) ((hasDerivAt_id' (x i)).const_mul (weights k i))).congr_deriv
    (by simp [mul_comm])

end Circular
end Transnormal
end Heat.Flows
