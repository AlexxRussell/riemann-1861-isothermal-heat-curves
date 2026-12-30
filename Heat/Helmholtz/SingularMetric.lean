module

public import Heat.Helmholtz.SingularLift
public import Heat.Helmholtz.UmbilicTrace

@[expose] public section

/-! The orthogonal frame formed by the normal, the projected gradient and the vertical field. -/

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

def width (X : Model p) := normal X ⬝ᵥ normal X
def mix (X : Model p) := normal X ⬝ᵥ Line.grad X.b
def area (X : Model p) := X.field ⬝ᵥ X.field
def slope (X : Model p) := X.V 1 0
def bend (X : Model p) := X.V 0 1 + X.V 0 0 * slope X

lemma area_unit (h : System M X) : IsUnit (area X) := h.frame.regular

lemma width_unit (h : System M X) : IsUnit (width X) := by
  apply Recovery.unit
  rw [width,seed_dot]
  exact (normal_pos (regular h)).ne'

lemma field_formula (X : Model p) : X.field = normal X ⨯₃ Line.grad X.b := by
  rw [normal,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,cross_self,
    smul_zero,sub_zero]
  rfl

lemma area_formula (X : Model p) : area X = width X*X.t - mix X*mix X := by
  rw [area,field_formula,cross_dot_cross,dotProduct_comm (Line.grad X.b) (normal X)]
  rfl

lemma mix_eq (h : System M X) : mix X = X.D 0 0 := by
  rw [mix,normal,sub_dotProduct,smul_dotProduct,smul_eq_mul,h.frame.mixed,h.frame.last]
  ring

lemma width_eq (h : System M X) (hx : singular X) :
    width X = X.C 0 0 - 2 * X.V 0 0 * X.D 0 0 := by
  simp only [width,normal,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (Line.grad X.b) (Line.grad X.a),h.frame.first,h.frame.mixed,
    h.frame.last,show X.U 0 0 = _ from hx]
  ring

lemma tangent_normal (X : Model p) : tangent X ⬝ᵥ normal X = 0 := by
  rw [tangent,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    dotProduct_comm (Line.grad X.b),mul_comm,sub_self]

lemma tangent_b (X : Model p) : tangent X ⬝ᵥ Line.grad X.b = area X := by
  rw [tangent,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    area_formula]
  rfl

lemma tangent_square (X : Model p) : tangent X ⬝ᵥ tangent X = width X * area X := by
  change tangent X ⬝ᵥ (width X • Line.grad X.b - mix X • normal X) = _
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,tangent_b,tangent_normal,
    smul_zero,sub_zero]
  rfl

lemma field_normal (X : Model p) : X.field ⬝ᵥ normal X = 0 := by
  rw [field_formula,dotProduct_comm,dot_self_cross]

lemma field_b (X : Model p) : X.field ⬝ᵥ Line.grad X.b = 0 := by
  rw [Model.field,dotProduct_comm,dot_cross_self]

lemma field_tangent (X : Model p) : X.field ⬝ᵥ tangent X = 0 := by
  rw [tangent,dotProduct_sub,dotProduct_smul,dotProduct_smul,field_b,field_normal,
    smul_zero,smul_zero,sub_zero]

lemma basis (h : System M X) (hn : U ⬝ᵥ normal X = 0)
    (hp : U ⬝ᵥ tangent X = 0) (ht : U ⬝ᵥ X.field = 0) : U = 0 := by
  have hb : U ⬝ᵥ Line.grad X.b = 0 := by
    rw [tangent,dotProduct_sub,dotProduct_smul,dotProduct_smul,hn,smul_zero,
      sub_zero,smul_eq_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left (width_unit h).ne_zero
  have hz := (area_unit h)
  rw [area,field_formula] at hz
  rw [field_formula] at ht
  funext j
  rw [← Recovery.axis_dot U j]
  exact Recovery.span_mem (I:=⊥) hz hn hb ht _

end Heat.Helmholtz.Singular
