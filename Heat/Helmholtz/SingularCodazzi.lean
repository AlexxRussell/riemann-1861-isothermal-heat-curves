module

public import Heat.Helmholtz.SingularShape

@[expose] public section

/-! Flatness in the two tangent directions forces a stationary principal curvature to agree with the other one wherever the frame rotates. -/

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

lemma dp_cross (k : Shape X ρ τ) : D (tangent X) (normal X) ⬝ᵥ X.field = 0 := by
  rw [derivative_normal,k.mixed,dotProduct_comm (Line.grad X.b),field_b,mul_zero,sub_zero]

lemma dt_normal (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    D X.field (normal X) = τ • X.field := by
  apply sub_eq_zero.mp
  apply basis h
  · have he := kill_width h hx
    rw [walk_width] at he
    rw [sub_dotProduct,smul_dotProduct,field_normal,smul_zero,sub_zero]
    exact (mul_eq_zero.mp he).resolve_left (Umbilic.two_ne p)
  · rw [sub_dotProduct,smul_dotProduct,field_tangent,smul_zero,sub_zero,
      derivative_normal,principal_symm,k.mixed,kill_row h.trackV,zero_mul,sub_zero]
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,derivative_normal,k.vertical,kill_row h.trackV,
    zero_mul,sub_zero]
  exact sub_self _

lemma dp_normal (k : Shape X ρ τ) (h : System M X) :
    ∃ u : germs p, D (tangent X) (normal X) = ρ • tangent X + u • normal X := by
  obtain ⟨w,hw⟩ := (width_unit h).exists_left_inv
  refine ⟨w * (D (tangent X) (normal X) ⬝ᵥ normal X),sub_eq_zero.mp ?_⟩
  apply basis h
  · rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,tangent_normal,
      smul_zero,zero_add,smul_eq_mul]
    unfold width at hw
    linear_combination -(D (tangent X) (normal X) ⬝ᵥ normal X)*hw
  · rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm (normal X),
      tangent_normal,smul_zero,add_zero,smul_eq_mul,k.tangent h,sub_self]
  rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm (tangent X),
    dotProduct_comm (normal X),field_tangent,field_normal,smul_zero,smul_zero,zero_add,
    dp_cross k,sub_zero]

lemma dp_symmetric (h : System M X) (hu : U ⬝ᵥ normal X = 0) :
    D U (normal X) ⬝ᵥ tangent X = D (tangent X) (normal X) ⬝ᵥ U := by
  rw [derivative_normal,derivative_normal,principal_symm,walk_v h,hu,bend_formula h,
    dotProduct_comm (Line.grad X.b) (tangent X),tangent_b,dotProduct_comm (Line.grad X.b)]
  unfold walk
  ring

lemma rotate_normal (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    (D X.field (tangent X) - D (tangent X) X.field) ⬝ᵥ normal X = 0 := by
  have he := walk_dot X.field (tangent X) (normal X)
  rw [tangent_normal,walk_zero,dt_normal k h hx,dotProduct_smul,dotProduct_comm (tangent X)
    X.field,field_tangent,smul_zero,add_zero] at he
  have hf := walk_dot (tangent X) X.field (normal X)
  rw [field_normal,walk_zero,dotProduct_comm X.field (D _ _),dp_cross k,add_zero] at hf
  rw [sub_dotProduct,←he,←hf,sub_zero]

lemma codazzi (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    (ρ-τ) * (D (tangent X) X.field ⬝ᵥ tangent X) = 0 := by
  obtain ⟨u,hu⟩ := dp_normal k h
  have he := congrArg (fun V => V ⬝ᵥ tangent X)
    (Umbilic.transport_comm X.field (tangent X) (normal X))
  rw [sub_dotProduct,dp_symmetric h (rotate_normal k h hx),hu,dt_normal k h hx,transport_add,
    transport_smul,transport_smul,transport_smul,dt_normal k h hx] at he
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (normal X) (tangent X),
    tangent_normal,field_tangent,k.basic h hx,dotProduct_comm (tangent X) (_-_),
    dotProduct_comm (normal X) (_-_),rotate_normal k h hx,sub_dotProduct] at he
  linear_combination he

end Heat.Helmholtz.Singular
