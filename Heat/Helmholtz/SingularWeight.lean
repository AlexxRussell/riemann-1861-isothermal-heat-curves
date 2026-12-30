module

public import Heat.Helmholtz.SingularODE

@[expose] public section

/-! The radial squared speed is constant on the parallel planes and affine in half the squared radius on the spherical leaves. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}
  {ρ τ m l h z : germs p} {q : Point} {κ : ℝ}

open Null (const)
variable {μ : ℝ} {A₀ : Scalar} {φ ψ : ℝ → ℝ}

def weight (m : germs p) (κ : ℝ) (x : ℝ) :=
  evaluate p (Umbilic.speed m) + 2*κ*(x-evaluate p m)

lemma weight_analytic (m : germs p) (κ : ℝ) (x : ℝ) : AnalyticAt ℝ (weight m κ) x :=
  analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

lemma Axis.weight_eq (k : Axis m κ) :
    Umbilic.speed m = const p (evaluate p (Umbilic.speed m)) +
      const p (2*κ) * (m - const p (evaluate p m)) := by
  have hc : ∀ U, walk U (Umbilic.speed m - const p (2*κ)*m) = 0 := by
    intro U
    rw [walk_sub,k.speed_diff,walk_mul,walk_const,map_mul,map_ofNat]
    ring
  have hk : Umbilic.speed m - const p (2*κ)*m =
      const p (evaluate p (Umbilic.speed m - const p (2*κ)*m)) := by
    exact Follows.same (L:=fun _ => 0) (by intro U; rw [hc,zero_mul])
      (by intro U; rw [walk_const,zero_mul]) (Line.evaluate_const _ _).symm
  simp only [map_sub,map_mul,Line.evaluate_const,map_ofNat] at hk ⊢
  linear_combination hk

lemma Axis.weight_at (hA : AnalyticAt ℝ A₀ p) (k : Axis (Null.atPoint hA) κ) :
    Umbilic.speed (Null.atPoint hA) =
    Null.atPoint ((weight_analytic (Null.atPoint hA) κ (A₀ p)).comp hA) := by
  exact k.weight_eq

lemma grad_scalar (hA : AnalyticAt ℝ A₀ p) (hφ : AnalyticAt ℝ φ (A₀ p)) :
    Line.grad (Null.atPoint (hφ.comp hA)) =
      Null.atPoint (hφ.deriv.comp hA) • Line.grad (Null.atPoint hA) :=
  gradient_comp hA hφ hφ.deriv
    (hφ.eventually_analyticAt.mono fun _ h => h.differentiableAt.hasDerivAt)

lemma lap_scalar (hA : AnalyticAt ℝ A₀ p) (k : Axis (Null.atPoint hA) κ)
    (hφ : AnalyticAt ℝ φ (A₀ p)) :
    Line.lap (Null.atPoint (hφ.comp hA)) =
      Null.atPoint (hφ.deriv.deriv.comp hA) * Umbilic.speed (Null.atPoint hA) +
      Null.atPoint (hφ.deriv.comp hA) * const p (3*κ) := by
  rw [←Recovery.div_gradient,grad_scalar hA hφ,Recovery.div_smul,Recovery.div_gradient,
    grad_scalar hA hφ.deriv,
    dotProduct_smul,smul_eq_mul,k.lap]
  rfl

end Heat.Helmholtz.Singular
