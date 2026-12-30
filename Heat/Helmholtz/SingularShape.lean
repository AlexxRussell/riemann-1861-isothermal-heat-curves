module

public import Heat.Helmholtz.SingularTrace

@[expose] public section

/-! On an exceptional sheet the two eigenvalues of the normal derivative differ by the bending term. -/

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

def corrected (X : Model p) : Surface p := fun A B =>
  principal X A B - 2 * walk A (X.V 0 0) * walk B X.b

lemma corrected_cross (h : System M X) (hc : IsRound X (corrected X)) :
    principal X (tangent X) X.field = 0 := by
  have he := hc.2
  simp only [corrected,kill_b,kill_row h.trackV,mul_zero,zero_mul,sub_zero,
    principal_symm X X.field (tangent X),←two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Umbilic.two_ne p)

lemma corrected_diag (h : System M X) (hc : IsRound X (corrected X)) :
    principal X (tangent X) (tangent X) =
      width X * principal X X.field X.field + 2*bend X*area X*area X := by
  have he := hc.1
  have hp : walk (tangent X) X.b = area X := tangent_b X
  simp only [corrected,kill_b,mul_zero,sub_zero,bend_formula h,hp] at he
  unfold width
  linear_combination he

structure Shape (X : Model p) (r s : germs p) : Prop where
  mixed : principal X (tangent X) X.field = 0
  vertical : principal X X.field X.field = s*area X
  diagonal : principal X (tangent X) (tangent X) = (2*r-s)*width X*area X
  gap : width X*(r-s) = bend X*area X

lemma shape (h : System M X) (hc : IsRound X (corrected X)) :
    ∃ r s, Shape X r s := by
  obtain ⟨w,hw⟩ := (width_unit h).exists_left_inv
  obtain ⟨j,hj⟩ := (area_unit h).exists_left_inv
  let s := j * principal X X.field X.field
  let r := s + w * bend X * area X
  have he : principal X X.field X.field = s*area X := by
    unfold s
    linear_combination -principal X X.field X.field * hj
  have hg : width X*(r-s) = bend X*area X := by
    unfold r
    linear_combination bend X*area X*hw
  refine ⟨r,s,corrected_cross h hc,he,?_,hg⟩
  linear_combination corrected_diag h hc + width X*he - 2*area X*hg

variable {ρ τ : germs p}

lemma Shape.trace (k : Shape X ρ τ) (h : System M X) :
    2*width X*ρ + principal X (normal X) (normal X) = width X*drift X := by
  apply (area_unit h).mul_left_cancel
  linear_combination trace_principal X - k.diagonal - width X * k.vertical

lemma Shape.basic (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    walk X.field ρ = 0 := by
  have he := congrArg (walk X.field) (k.trace h)
  simp only [walk_add,walk_mul,kill_width h hx,kill_component h hx,kill_drift h,walk_two,
    zero_mul,mul_zero,zero_add,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (Umbilic.two_ne p) (width_unit h).ne_zero)

lemma Shape.tangent (k : Shape X ρ τ) (h : System M X) :
    D (tangent X) (normal X) ⬝ᵥ tangent X = ρ*(tangent X ⬝ᵥ tangent X) := by
  rw [derivative_normal,bend_formula h,dotProduct_comm (Line.grad X.b),tangent_b,
    tangent_square,k.diagonal]
  linear_combination area X * k.gap

end Heat.Helmholtz.Singular
