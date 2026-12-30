module

public import Heat.Helmholtz.SingularBasic

@[expose] public section

/-! The normal component of the principal Hessian and its trace are basic on a singular sheet. -/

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

def drift (X : Model p) := Line.lap X.a - X.V 0 0 * Line.lap X.b

lemma kill_drift (h : System M X) : walk X.field (drift X) = 0 := by
  simp only [drift,h.lapA,h.lapB,walk_sub,walk_mul,walk_add,kill_row h.trackV,walk_const,
    kill_a,kill_b]
  ring

lemma principal_apply (X : Model p) (A B : Vec p) :
    principal X A B = H X.a A B - X.V 0 0 * H X.b A B := rfl

lemma principal_symm (X : Model p) (A B : Vec p) :
    principal X A B = principal X B A := by
  rw [principal_apply,principal_apply,H_symm X.a,H_symm X.b]

lemma derivative_normal (X : Model p) (A B : Vec p) :
    D A (normal X) ⬝ᵥ B =
      principal X A B - walk A (X.V 0 0) * (Line.grad X.b ⬝ᵥ B) := by
  rw [normal,transport_sub,transport_smul,sub_dotProduct,add_dotProduct,
    smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,principal_apply,H,H]
  ring

lemma walk_width (X : Model p) (A : Vec p) :
    walk A (width X) = 2 * (D A (normal X) ⬝ᵥ normal X) := by
  rw [width,walk_dot,dotProduct_comm (normal X),two_mul]

lemma normal_normal (X : Model p) :
    2 * principal X (normal X) (normal X) =
      walk (normal X) (width X) + 2 * walk (normal X) (X.V 0 0) * mix X := by
  rw [walk_width,derivative_normal,dotProduct_comm (Line.grad X.b),mix]
  ring

lemma kill_component (h : System M X) (hx : singular X) :
    walk X.field (principal X (normal X) (normal X)) = 0 := by
  have hh := congrArg (walk X.field) (normal_normal X)
  simp only [walk_mul,walk_add,walk_two,basic_normal h hx (kill_width h hx),
    basic_normal h hx (kill_row h.trackV 0 0),kill_mix h,zero_mul,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Umbilic.two_ne p)

lemma trace_frame (X : Model p) (f : germs p) :
    H f (tangent X) (tangent X) + width X * H f X.field X.field +
    area X * H f (normal X) (normal X) = width X * area X * Line.lap f := by
  have he := Recovery.metric_trace f (normal X) (Line.grad X.b)
  rw [←field_formula] at he
  change X.t * _ - 2 * mix X * _ + width X * _ = area X * _ - _ at he
  change H f (width X • Line.grad X.b - mix X • normal X)
    (width X • Line.grad X.b - mix X • normal X) + _ + _ = _
  rw [Umbilic.H_left,Umbilic.H_right,Umbilic.H_right,H_symm f (Line.grad X.b) (normal X)]
  linear_combination width X*he + H f (normal X) (normal X) * (area_formula X)

lemma trace_principal (X : Model p) :
    principal X (tangent X) (tangent X) + width X * principal X X.field X.field +
    area X * principal X (normal X) (normal X) = width X * area X * drift X := by
  simp only [principal_apply,drift]
  linear_combination trace_frame X X.a - X.V 0 0 * trace_frame X X.b

end Heat.Helmholtz.Singular
