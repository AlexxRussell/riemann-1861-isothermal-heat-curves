module

public import Heat.Helmholtz.EllipticRoot

@[expose] public section

/-! The derivative of the simple root, the squared length and the coefficient measuring failure of exactness. -/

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

def dz (X : Model p) (z : Q p) := z*coefA X z - coefB X z
def slope (X : Model p) (z : Q p) := Ring.inverse (gap X z) * (-coefA X z)
def turn (X : Model p) (z : Q p) := Ring.inverse (gap X z) * dz X z
def scaleA (X : Model p) (z : Q p) := row X.C 1 0 + 2*z*row X.D 1 0
def scaleB (X : Model p) (z : Q p) := row X.C 0 1 + 2*z*row X.D 0 1
def widthA (X : Model p) (z : Q p) := scaleA X z + 2*row X.D 0 0*slope X z
def widthB (X : Model p) (z : Q p) := scaleB X z - z*scaleA X z + 2*row X.D 0 0*turn X z
def torsion (X : Model p) (z : Q p) :=
  2*rad X z*coefA X z - (gap X z*(scaleB X z - z*scaleA X z)+2*row X.D 0 0*dz X z)
def denom (X : Model p) (z : Q p) := 2*rad X z*gap X z
def defect (X : Model p) (z : Q p) := Ring.inverse (denom X z)*torsion X z

lemma Branch.slope_eq (h : Branch X z) : gap X z*Elliptic.slope X z = -coefA X z :=
  Ring.mul_inverse_cancel_left _ _ h.simple

lemma Branch.turn_eq (h : Branch X z) : gap X z*Elliptic.turn X z = dz X z :=
  Ring.mul_inverse_cancel_left _ _ h.simple

lemma Branch.denom_unit (h : Branch X z) (hs : System M X) : IsUnit (Elliptic.denom X z) :=
  ((two p).mul (h.nonzero hs)).mul h.simple

lemma Branch.defect_eq (h : Branch X z) (hs : System M X) :
    Elliptic.denom X z*Elliptic.defect X z = torsion X z :=
  Ring.mul_inverse_cancel_left _ _ (h.denom_unit hs)

lemma Branch.widthB_eq (h : Branch X z) (hs : System M X) :
    Elliptic.widthB X z = -(2*(Elliptic.slope X z+Elliptic.defect X z)*rad X z) := by
  have he := h.defect_eq hs
  unfold Elliptic.denom torsion at he
  apply h.simple.mul_left_cancel
  unfold Elliptic.widthB
  linear_combination he + 2*rad X z*h.slope_eq + 2*row X.D 0 0*h.turn_eq

lemma Branch.grad (h : Branch X z) (hs : System M X) :
    G z = Elliptic.slope X z • nv X z + Elliptic.turn X z • gb X := by
  funext i
  have hh := congrArg (fun f => G f i) h.root
  simp only [sq,G_add,G_mul,G_two,G_zero,track hs.trackU,track hs.trackV,zero_add,
    Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hh
  apply h.simple.mul_left_cancel
  have ht := h.turn_eq
  have hk := h.slope_eq
  simp only [nv,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold dz at ht
  simp only [gap,coefA,coefB] at ht hk ⊢
  linear_combination hh - (ga X i+z*gb X i)*hk - gb X i*ht

end Heat.Helmholtz.Elliptic
