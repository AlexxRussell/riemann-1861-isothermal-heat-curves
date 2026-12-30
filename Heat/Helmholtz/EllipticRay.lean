module

public import Heat.Helmholtz.EllipticFrame

@[expose] public section

/-! The null asymptotic tangent arises from the nonvanishing mixed coefficient. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

lemma Branch.ray_b (h : Branch X z) (hs : System M X) :
    ray X z ⬝ᵥ gb X = area X z := by
  rw [ray,add_dotProduct,smul_dotProduct,h.pv_b hs,tv_b,smul_zero,add_zero]

lemma Branch.ray_n (h : Branch X z) (hs : System M X) :
    ray X z ⬝ᵥ nv X z = 0 := by
  rw [ray,add_dotProduct,smul_dotProduct,h.pv_n hs,tv_n,smul_zero,add_zero]

lemma tv_p (X : Model p) (z : Q p) : tv X z ⬝ᵥ pv X z = 0 := by
  rw [pv,dotProduct_sub,dotProduct_smul,dotProduct_smul,tv_b,tv_n,smul_zero,smul_zero,
    sub_self]

lemma Resonant.null_eq (h : Resonant X z) (hs : System M X) :
    ray X z ⬝ᵥ ray X z = 0 := by
  have hp : pv X z ⬝ᵥ pv X z = rad X z * area X z := by
    nth_rw 2 [pv]
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,h.pv_b hs,h.pv_n hs,smul_zero,
      sub_zero,smul_eq_mul]
  rw [ray,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hp,
    dotProduct_comm (pv X z) (tv X z),tv_p]
  unfold area
  linear_combination (tv X z ⬝ᵥ tv X z)*h.phase_sq

lemma form_expand (X : Model p) (z t : Q p) (A B : V p) :
    form X z (A+t • B) (A+t • B) = form X z A A +
      t*(form X z A B+form X z B A)+t^2*form X z B B := by
  simp only [form,hess,move_add_left,move_smul_left,add_dotProduct,dotProduct_add,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

lemma Branch.bend (h : Branch X z) (hs : System M X) :
    ray X z ⬝ᵥ move (ray X z) (nv X z) =
      form X z (ray X z) (ray X z) + turn X z * (area X z)^2 := by
  have hz : along (ray X z) z = turn X z * area X z := by
    rw [along,h.grad hs,dotProduct_add,dotProduct_smul,dotProduct_smul,h.ray_b hs,h.ray_n hs,
      smul_zero,zero_add,smul_eq_mul]
  rw [show move (ray X z) (nv X z) =
    move (ray X z) (ga X) + (along (ray X z) z • gb X+z • move (ray X z) (gb X)) by
      exact (move_add _ _ _).trans (congrArg (_ + ·) (move_smul _ _ _)),
    dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,hz,h.ray_b hs,smul_eq_mul,
    smul_eq_mul,dotProduct_comm (ray X z) (move _ _),dotProduct_comm (ray X z) (move _ _)]
  unfold form hess ga gb
  ring

lemma Resonant.asymptotic (h : Resonant X z) (hs : System M X) :
    ray X z ⬝ᵥ move (ray X z) (nv X z) = 0 := by
  rw [h.bend hs,ray,form_expand,h.phase_sq]
  apply h.simple.mul_left_cancel
  have hh := h.phase_eq
  unfold off diag at hh
  linear_combination hh+(area X z)^2*h.turn_eq

lemma Resonant.isRay (h : Resonant X z) (hs : System M X) :
    Ray (nv X z) (gb X) (ray X z) :=
  ⟨by rw [h.ray_b hs]; exact area_unit hs z,h.ray_n hs,h.null_eq hs,h.asymptotic hs⟩

end Heat.Helmholtz.Elliptic
