module

public import Heat.Flows.SurfaceAffine
public import Heat.Helmholtz.SingularHomothety
public import Heat.Helmholtz.CylinderBochner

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

lemma width_invariant (ha : Axis m κ) (hz : walk (Line.grad m) z = 0) :
    walk (Line.grad m) (Umbilic.speed m * Umbilic.speed z) = 0 := by
  have h₂ : walk (Line.grad m) (z*z) = 0 := by rw [walk_mul,hz,mul_zero,zero_mul,zero_add]
  have hh := ha.invariant h₂
  have he : Umbilic.speed m * Line.lap (z*z) =
      (Umbilic.speed m * Line.lap z) * z + (Umbilic.speed m * Line.lap z) * z +
      (Umbilic.speed m * Umbilic.speed z + Umbilic.speed m * Umbilic.speed z) := by
    rw [Recovery.lap_mul]
    unfold Umbilic.speed
    ring
  rw [he,walk_add,walk_add,walk_mul,ha.invariant hz,hz,zero_mul,mul_zero,zero_add,
    zero_add,zero_add,walk_add,← two_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Umbilic.two_ne x)

lemma germ_dot (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    Line.grad (Null.atPoint ha) ⬝ᵥ Line.grad (Null.atPoint hb) = Null.atPoint (anaDot (anaGrad ha) (anaGrad hb)) := by
  rw [Line.grad_at,Line.grad_at,Line.dot_pack]

lemma normal_zero (ha : AnalyticAt ℝ a x) (hf : AnalyticAt ℝ f x)
    (he : Line.grad m = z • Line.grad (Null.atPoint ha)) (hn : Line.evaluate x z ≠ 0)
    (hw : walk (Line.grad m) (Null.atPoint hf) = 0) :
    fderiv ℝ f x (gradient a x) = 0 := by
  rw [walk,he,smul_dotProduct,smul_eq_mul,germ_dot ha hf] at hw
  have hh := congrArg (Line.evaluate x) hw
  rw [map_mul,Line.evaluate_at,map_zero] at hh
  rw [derivative_dot hf.differentiableAt,dotProduct_comm]
  exact (mul_eq_zero.mp hh).resolve_left hn

lemma Frame.unit_germ (h : Frame B a b g) (hx : x ∈ B) :
    Umbilic.speed (Null.atPoint (h.first _ hx)) = 1 := by
  rw [Umbilic.speed,germ_dot]
  apply (Null.eq_iff _ (analyticAt_const (v := (1:ℝ)))).mpr
  exact (h.dom.eventually_mem hx).mono fun _ hy => h.unit _ hy

lemma Frame.tangent (h : Frame B a b g) (hx : x ∈ B)
    (he : Line.grad m = z • Line.grad (Null.atPoint (h.first _ hx))) :
    walk (Line.grad m) (Null.atPoint (h.second _ hx)) = 0 := by
  rw [walk,he,smul_dotProduct,smul_eq_mul,germ_dot]
  apply mul_eq_zero_of_right
  rw [Null.zero_iff]
  exact (h.dom.eventually_mem hx).mono fun _ hy => h.perpendicular _ hy

lemma Frame.scale (h : Frame B a b g) (hx : x ∈ B)
    (he : Line.grad m = z • Line.grad (Null.atPoint (h.first _ hx))) : Umbilic.speed m = z*z := by
  rw [Umbilic.speed,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change z * (z * Umbilic.speed (Null.atPoint (h.first _ hx))) = _
  rw [h.unit_germ hx,mul_one]

end Surface
end Transnormal
end Heat.Flows
