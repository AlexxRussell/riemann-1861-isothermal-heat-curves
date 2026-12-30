module

public import Heat.Helmholtz.SingularWeight

@[expose] public section

/-! Write the radial equations in one real variable, using half the squared distance as the spherical coordinate. -/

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

def ScalarEquation (m : germs p) (κ r μ : ℝ) (φ ψ : ℝ → ℝ) (z : ℝ) :=
  weight m κ z * (deriv (deriv φ) z * weight m κ z + deriv φ z * (3*κ)) + r*ψ z =
    μ * weight m κ z * φ z

lemma equation_iff (hA : AnalyticAt ℝ A₀ p) (k : Axis (Null.atPoint hA) κ)
    (hu : IsUnit (Umbilic.speed (Null.atPoint hA)))
    (hφ : AnalyticAt ℝ φ (A₀ p)) (hψ : AnalyticAt ℝ ψ (A₀ p)) :
    (Umbilic.speed (Null.atPoint hA) * Line.lap (Null.atPoint (hφ.comp hA)) +
      const p r * Null.atPoint (hψ.comp hA) =
      const p μ * Umbilic.speed (Null.atPoint hA) * Null.atPoint (hφ.comp hA)) ↔
    ∀ᶠ z in 𝓝 (A₀ p), ScalarEquation (Null.atPoint hA) κ r μ φ ψ z := by
  rw [lap_scalar hA k hφ,k.weight_at hA,Subtype.ext_iff]
  let S := weight (Null.atPoint hA) κ
  let L : Scalar := fun y => S (A₀ y) * (deriv (deriv φ) (A₀ y) * S (A₀ y) +
    deriv φ (A₀ y) * (3*κ)) + r * ψ (A₀ y)
  let R : Scalar := fun y => μ * S (A₀ y) * φ (A₀ y)
  change ((L : Germ (𝓝 p) ℝ) = (R : Germ (𝓝 p) ℝ)) ↔ _
  rw [Germ.coe_eq]
  constructor
  · exact (Fiber.Envelope.open_label hA (noncritical hA hu)).recover
      (ScalarEquation (Null.atPoint hA) κ r μ φ ψ)
  exact fun he => hA.continuousAt.eventually he

def RadialSystem (m : germs p) (κ r s μ : ℝ) (φ ψ : ℝ → ℝ) :=
  ∀ᶠ z in 𝓝 (evaluate p m), ScalarEquation m κ r μ φ ψ z ∧ ScalarEquation m κ s μ ψ ψ z

lemma system_iff (hA : AnalyticAt ℝ A₀ p) (k : Axis (Null.atPoint hA) κ)
    (hu : IsUnit (Umbilic.speed (Null.atPoint hA)))
    (hφ : AnalyticAt ℝ φ (A₀ p)) (hψ : AnalyticAt ℝ ψ (A₀ p)) :
    Equations (Null.atPoint hA) (Null.atPoint (hφ.comp hA)) (Null.atPoint (hψ.comp hA)) r s μ ↔
      RadialSystem (Null.atPoint hA) κ r s μ φ ψ := by
  rw [Equations,equation_iff hA k hu hφ hψ,equation_iff hA k hu hψ hψ,
    RadialSystem,Line.evaluate_at,eventually_and]

end Heat.Helmholtz.Singular
