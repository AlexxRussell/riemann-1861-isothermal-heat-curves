module

public import Heat.Helmholtz.SingularBend

@[expose] public section

/-! Flatness and the nonzero angular speed force the normal acceleration to have no tangential part. -/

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

lemma across_field (k : Shape X ρ τ) (h : System M X) (hx : singular X) (U : Vec p) :
    D U (normal X) ⬝ᵥ X.field = ρ * (U ⬝ᵥ X.field) := by
  have he := derivative_normal X X.field U
  rw [dt_normal k h hx,smul_dotProduct,smul_eq_mul,kill_row h.trackV,zero_mul,sub_zero,
    dotProduct_comm X.field U] at he
  rw [derivative_normal,dotProduct_comm (Line.grad X.b),field_b,mul_zero,sub_zero,
    principal_symm,←he,k.equal h hx]

def acceleration (X : Model p) := D (normal X) (normal X)

lemma acceleration_field (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    acceleration X ⬝ᵥ X.field = 0 := by
  rw [acceleration,across_field k h hx,dotProduct_comm,field_normal,mul_zero]

lemma acceleration_rotation (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    acceleration X ⬝ᵥ D (tangent X) X.field = 0 := by
  obtain ⟨u,hu⟩ := dp_normal k h
  have he := congrArg (fun V => V ⬝ᵥ X.field)
    (Umbilic.transport_comm (tangent X) (normal X) (normal X))
  rw [sub_dotProduct,across_field k h hx,hu,transport_add,transport_smul,transport_smul,
    add_dotProduct,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct] at he
  have hf := walk_dot (tangent X) (acceleration X) X.field
  rw [acceleration_field k h hx,walk_zero] at hf
  have ha := acceleration_field k h hx
  unfold acceleration at hf ha ⊢
  simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (tangent X) X.field,dotProduct_comm (normal X) X.field,
    field_tangent,field_normal,ha] at he
  linear_combination -he - hf

lemma acceleration_tangent (k : Shape X ρ τ) (h : System M X) (hx : singular X) :
    acceleration X ⬝ᵥ tangent X = 0 := by
  let U := D (tangent X) X.field
  have hn : U ⬝ᵥ normal X = 0 := by
    have he := walk_dot (tangent X) X.field (normal X)
    rw [field_normal,walk_zero,dotProduct_comm X.field (D _ _),dp_cross k,add_zero] at he
    exact he.symm
  have hu : U ⬝ᵥ Line.grad X.b ≠ 0 := by
    intro h₀
    apply rotation k h hx
    change U ⬝ᵥ tangent X = 0
    rw [tangent,dotProduct_sub,dotProduct_smul,dotProduct_smul,h₀,hn,smul_zero,smul_zero,
      sub_zero]
  have he := metric_formula (normal X) (Line.grad X.b) U (acceleration X)
  dsimp only at he
  rw [←field_formula,dotProduct_comm X.field (acceleration X),acceleration_field k h hx,
    dotProduct_comm U (acceleration X),acceleration_rotation k h hx,dotProduct_comm (normal X) U,
    hn,dotProduct_comm (Line.grad X.b) U] at he
  apply mul_left_cancel₀ hu
  rw [tangent,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm (acceleration X) (Line.grad X.b),dotProduct_comm (acceleration X) (normal X)]
  linear_combination -he

end Heat.Helmholtz.Singular
