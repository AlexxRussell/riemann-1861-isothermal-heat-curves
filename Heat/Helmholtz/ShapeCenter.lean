module

public import Heat.Helmholtz.ShapeRiccati

@[expose] public section

/-! The complex focal map and its derivative. -/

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

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

variable {P R : V p} {α β γ : Q p}

variable {q : Q p} {J : Module.End (Q p) (V p)}

def spatial (p : Point) := realV (Singular.position p)
def center (u : Q p) := spatial p - u • G u

lemma coord_grad (p : Point) (i : Fin 3) :
    Line.grad (Singular.position p i) = Pi.single i 1 := by
  funext j
  let e : Umbilic.Vec p := Pi.single j 1
  have he : e ⬝ᵥ Line.grad (Singular.position p i) = e i :=
    congrFun (Singular.move_position e) i
  simpa [e,Pi.single_apply,eq_comm] using he

lemma spatial_grad (p : Point) (i : Fin 3) : G (spatial p i) = base p i := by
  change G (emb p (Singular.position p i)) = _
  rw [G_real,coord_grad]
  funext j
  by_cases h : j=i
  · subst j
    simp [realV,base]
  simp [realV,base,h]

lemma move_spatial (A : V p) : move A (spatial p) = A := by
  funext i
  rw [move,along,spatial_grad,dotProduct_comm,base_dot]

lemma move_center (A : V p) (u : Q p) :
    move A (center u) = plane (G u) A - u • move A (G u) := by
  rw [center,move_sub,move_spatial,move_smul,sub_add_eq_sub_sub,plane,along]

lemma Regular.center_symm (h : Regular u) : Closed (center u) := by
  intro A B
  rw [move_center,move_center,sub_dotProduct,sub_dotProduct,plane_form,plane_form,
    smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,dotProduct_comm A B]
  have he : move A (G u) ⬝ᵥ B = move B (G u) ⬝ᵥ A := h.tangent.symmetric _ _
  rw [he]
  ring

lemma Regular.center_tangent (h : Regular u) : Tangent (G u) (jacobi (center u)) := by
  refine ⟨h.center_symm,?_⟩
  change move (G u) (center u) = 0
  rw [move_center,plane,h.potential.1,one_smul,sub_self,show move (G u) (G u) = 0 from
    h.tangent.axis,smul_zero,sub_zero]

lemma Regular.center_twice (h : Regular u) (A : V p) :
    move (move A (center u)) (center u) =
      plane (G u) A - (2*u) • move A (G u) + (u^2) • move (move A (G u)) (G u) := by
  have hn : move A (center u) ⬝ᵥ G u = 0 := h.center_tangent.normal A
  have hz : move (G u) (G u) = 0 := h.tangent.axis
  rw [move_center,plane,hn,zero_smul,sub_zero,move_center,
    move_sub_left,move_smul_left,plane,move_sub_left,move_smul_left,hz,smul_zero,sub_zero]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Heat.Helmholtz.Elliptic
