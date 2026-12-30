module

public import Heat.Helmholtz.SingularAcceleration

@[expose] public section

/-! A normal to an exceptional sheet has a scalar derivative modulo the normal line in all directions. -/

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
  {ρ τ : germs p}

lemma across_tangent (k : Shape X ρ τ) (h : System M X) (hx : singular X)
    (hc : IsRound X (corrected X)) (U : Vec p) :
    D U (normal X) ⬝ᵥ tangent X = ρ * (U ⬝ᵥ tangent X) := by
  obtain ⟨u,hu⟩ := dp_normal k h
  have he (Z : Vec p) : D Z (normal X) ⬝ᵥ tangent X =
      ρ * (Z ⬝ᵥ tangent X) + (u-slope X*area X)*(Z ⬝ᵥ normal X) := by
    have hg := derivative_normal X (tangent X) Z
    rw [hu,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      bend_formula h,no_bend h hx hc,zero_mul,zero_mul,sub_zero,
      dotProduct_comm (tangent X),dotProduct_comm (normal X)] at hg
    rw [derivative_normal,principal_symm,←hg,walk_v h,no_bend h hx hc,
      dotProduct_comm (Line.grad X.b),tangent_b]
    ring
  have hw := he (normal X)
  rw [show D (normal X) (normal X) ⬝ᵥ tangent X = 0 from acceleration_tangent k h hx,
    dotProduct_comm (normal X) (tangent X),tangent_normal,mul_zero,zero_add] at hw
  have hz := (mul_eq_zero.mp hw.symm).resolve_right (width_unit h).ne_zero
  rw [he,hz,zero_mul,add_zero]

def Radial (X : Model p) (ρ : germs p) (L : Vec p → germs p) :=
  ∀ U : Vec p, D U (normal X) = ρ • U + L U • normal X

lemma radial (k : Shape X ρ τ) (h : System M X) (hx : singular X)
    (hc : IsRound X (corrected X)) : ∃ L, Radial X ρ L := by
  obtain ⟨w,hw⟩ := (width_unit h).exists_left_inv
  let L (U : Vec p) := w * (D U (normal X) ⬝ᵥ normal X - ρ*(U ⬝ᵥ normal X))
  refine ⟨L,fun U => sub_eq_zero.mp ?_⟩
  apply basis h
  · rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    unfold L
    unfold width at hw
    linear_combination -(D U (normal X) ⬝ᵥ normal X - ρ*(U ⬝ᵥ normal X))*hw
  · rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
      dotProduct_comm (normal X),tangent_normal,smul_zero,add_zero,smul_eq_mul,
      across_tangent k h hx hc,sub_self]
  rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm (normal X),field_normal,smul_zero,add_zero,smul_eq_mul,
    across_field k h hx,sub_self]

end Heat.Helmholtz.Singular
