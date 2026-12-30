module

public import Heat.Helmholtz.EllipticWidth

@[expose] public section

/-! A polynomial frame and the two anisotropy coefficients of the characteristic form. -/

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

def tv (X : Model p) (z : Q p) := nv X z ⨯₃ gb X
def area (X : Model p) (z : Q p) := tv X z ⬝ᵥ tv X z
def pv (X : Model p) (z : Q p) :=
  rad X z • gb X - (nv X z ⬝ᵥ gb X) • nv X z

def form (X : Model p) (z : Q p) (A B : V p) :=
  hess (emb p X.a) A B + z * hess (emb p X.b) A B

def diag (X : Model p) (z : Q p) :=
  gap X z * (form X z (pv X z) (pv X z)-rad X z*form X z (tv X z) (tv X z)) +
  area X z^2 * dz X z

def off (X : Model p) (z : Q p) :=
  gap X z * (form X z (pv X z) (tv X z) + form X z (tv X z) (pv X z))
def coupling (X : Model p) (z : Q p) := coefB X z - other X z * coefA X z
def test (X : Model p) (z : Q p) := diag X z^2 + rad X z * off X z^2
def phase (X : Model p) (z : Q p) := Ring.inverse (off X z)*(-diag X z)
def ray (X : Model p) (z : Q p) := pv X z + phase X z • tv X z

structure Resonant (X : Model p) (z : Q p) : Prop extends Branch X z where
  shear : IsUnit (off X z)
  flat : coupling X z = 0
  vanish : test X z = 0

lemma Resonant.phase_eq (h : Resonant X z) : off X z * phase X z = -diag X z :=
  Ring.mul_inverse_cancel_left _ _ h.shear

lemma Resonant.phase_sq (h : Resonant X z) : phase X z ^ 2 = -rad X z := by
  apply (h.shear.pow 2).mul_left_cancel
  rw [← mul_pow,h.phase_eq,neg_sq]
  have ht := h.vanish
  unfold test at ht
  linear_combination ht

lemma area_eq (X : Model p) (z : Q p) : area X z = emb p (Singular.area X) := by
  have ht : tv X z = realV X.field := by
    rw [tv,nv,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,
      smul_zero,add_zero,ga,gb,G_real,G_real,real_cross]
    rfl
  rw [area,ht,real_dot]
  rfl

lemma area_unit (hs : System M X) (z : Q p) : IsUnit (area X z) := by
  rw [area_eq]
  exact (Singular.area_unit hs).map _

lemma tv_n (X : Model p) (z : Q p) : tv X z ⬝ᵥ nv X z = 0 := by
  rw [tv,dotProduct_comm,dot_self_cross]

lemma tv_b (X : Model p) (z : Q p) : tv X z ⬝ᵥ gb X = 0 := by
  rw [tv,dotProduct_comm,dot_cross_self]

lemma Branch.pv_b (h : Branch X z) (hs : System M X) : pv X z ⬝ᵥ gb X = area X z := by
  rw [pv,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,area,tv,
    cross_dot_cross,h.width hs,dotProduct_comm (gb X) (nv X z)]

lemma Branch.pv_n (h : Branch X z) (hs : System M X) : pv X z ⬝ᵥ nv X z = 0 := by
  rw [pv,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,h.width hs,
    dotProduct_comm (gb X) (nv X z),mul_comm,sub_self]

end Heat.Helmholtz.Elliptic
