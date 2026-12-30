module

public import Heat.Flows.SurfaceAxis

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

open Heat.Helmholtz.Umbilic (walk walk_mul walk_add)
open Heat.Helmholtz.Singular (Axis affineLabel radiusLabel)
variable {m z : Null.germs x} {κ : ℝ}

variable {q : Point}

def height (q : Point) (x : Point) := q ⬝ᵥ x

lemma height_partials (q : Point) :
    Partials (height q) (fun _ => q 0) (fun _ => q 1) (fun _ => q 2) := by
  constructor <;> funext x <;> apply coordinate_of_deriv <;>
    simp [height,dot₃,Function.update] <;> compute_derivative

lemma height_gradient (q x : Point) : gradient (height q) x = q := by
  rw [(height_partials q).grad]
  funext i
  fin_cases i <;> simp

lemma height_lap (q x : Point) : laplacian (height q) x = 0 := by
  simpa using (height_partials q).trace (x := x) (r := 0) (s := 0) (t := 0)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)

lemma Frame.plane (h : Frame B (height q) b (fun _ => 0)) :
    Fixed B (height q) b (fun _ => 0) (fun _ => 1) := by
  apply h.fixed (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero)
  intro y hy
  refine ⟨affineLabel y q,1,0,Or.inl ⟨rfl,q,rfl⟩,?_,by simp,?_⟩
  · rw [Singular.affine_grad,one_smul,Line.grad_at]
    funext i
    apply (Null.eq_iff (analyticAt_const (v := q i))
      (anaCoord (anaGrad (h.first _ hy)) i)).mpr
    filter_upwards with z
    exact (congrFun (height_gradient q z) i).symm
  rw [one_mul]
  rfl

lemma fixed_height (hu : Snapshot.System B I (height q) b u) (hq : q ⬝ᵥ q = 1)
    (hb : AnalyticOnNhd ℝ b B) (ht : ∀ y ∈ B, q ⬝ᵥ gradient b y = 0)
    (hv : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank (height q) b U y = 2) :
    Fixed B (height q) b (fun _ => 0) (fun _ => 1) := by
  have ha : AnalyticOnNhd ℝ (height q) B := fun y _ => anaDot analyticAt_const analyticAt_id
  exact Frame.plane ⟨hu.dom,ha,hb,hu.reg,fun _ _ => by rw [height_gradient,hq],
    fun _ hy => by rw [height_gradient,ht _ hy],fun y _ => height_lap q y,
    fun _ _ => analyticAt_const,hv⟩

theorem plane (hu : Snapshot.System B I (height q) b u) (hx : x ∈ B) (hq : q ⬝ᵥ q = 1)
    (hb : AnalyticOnNhd ℝ b B) (ht : ∀ y ∈ B, q ⬝ᵥ gradient b y = 0)
    (hv : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank (height q) b U y = 2) :
    ∃ (H : ℝ → ℝ) (μ η : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ r ∈ b '' B, 0 < deriv H r) ∧ Plane B (height q) (H ∘ b) μ η := by
  simpa only [Plane,div_one] using (fixed_height hu hq hb ht hv).orthogonal hu hx

end Surface
end Transnormal
end Heat.Flows
