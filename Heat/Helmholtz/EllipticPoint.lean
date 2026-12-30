module

public import Heat.Helmholtz.EllipticRay

@[expose] public section

/-! Evaluation recovers precisely the characteristic equations of the two-root test. -/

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

open Singular (bil skew shear horiz trans)
open Roots (axisB formA formB pencil)

lemma ev_rad (h : Branch X z) (hs : System M X) :
    ev p (rad X z) = Roots.radius X (ev p z) := by
  rw [← h.width hs,value_dot,value_nv]
  rfl

lemma value_tv (X : Model p) (z : Q p) :
    value (tv X z) = trans (Roots.normal X (ev p z)) (vec (axisB X)) := by
  rw [tv,value_cross,value_nv,value_gb]
  rfl

lemma value_pv (h : Branch X z) (hs : System M X) :
    value (pv X z) = horiz (Roots.normal X (ev p z)) (vec (axisB X)) := by
  rw [pv,value_sub,value_smul,value_smul,ev_rad h hs,value_dot,value_nv,value_gb]
  rfl

lemma ev_area (X : Model p) (z : Q p) : ev p (area X z) = ↑(Roots.area X) := by
  rw [area_eq,ev_emb,Singular.area,Singular.seed_dot,Model.field,Singular.seed_cross]
  rfl

lemma ev_form (X : Model p) (z : Q p) (A B : V p) :
    ev p (form X z A B) =
    bil (pencil (formA X) (formB X) (ev p z)) (value A) (value B) := by
  rw [form,map_add,map_mul,value_hess,value_hess]
  simp only [pencil,formA,formB,Singular.bil_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,mul_left_comm (ev p z)]

lemma ev_off (h : Branch X z) (hs : System M X) :
    ev p (off X z) = Roots.off X (ev p z) := by
  rw [off,map_mul,map_add,ev_gap,ev_form,ev_form,value_tv,value_pv h hs]
  rfl

lemma ev_coefA (X : Model p) (z : Q p) : ev p (coefA X z) = Roots.left X (ev p z) := by
  simp only [coefA,Roots.left,map_add,map_mul,map_ofNat,ev_row]

lemma ev_coefB (X : Model p) (z : Q p) : ev p (coefB X z) = Roots.right X (ev p z) := by
  simp only [coefB,Roots.right,map_add,map_mul,map_ofNat,ev_row]

lemma ev_diag (h : Branch X z) (hs : System M X) :
    ev p (diag X z) = Roots.diag X (ev p z) := by
  simp only [diag,dz,map_add,map_sub,map_mul,map_pow,ev_gap,ev_area,ev_form,ev_rad h hs,ev_coefA,
    ev_coefB,value_pv h hs,value_tv,Roots.diag,Roots.radius,Singular.skew]
  ring

lemma ev_test (h : Branch X z) (hs : System M X) :
    ev p (test X z) = Roots.test X (ev p z) := by
  simp only [test,map_pow,map_add,map_mul,ev_diag h hs,ev_rad h hs,ev_off h hs,Roots.test]

lemma drift (X : Model p) (z : Q p) :
    Roots.drift X (ev p z) = -(↑(Roots.area X))^2 * ev p (coupling X z) := by
  simp only [coupling,other,map_sub,map_mul,map_neg,map_ofNat,ev_coefA,ev_coefB,ev_v,
    Roots.drift,Roots.opp]

end Heat.Helmholtz.Elliptic
