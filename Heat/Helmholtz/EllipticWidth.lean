module

public import Heat.Helmholtz.EllipticSlope

@[expose] public section

/-! The characteristic normal satisfies the connection hypotheses and hence the extra characteristic equation. -/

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

lemma Branch.rad_grad (h : Branch X z) (hs : System M X) :
    G (rad X z) = widthA X z • nv X z + Elliptic.widthB X z • gb X := by
  funext i
  simp only [rad,G_add,G_mul,G_two,track hs.trackC,track hs.trackD,zero_add,h.grad hs,
    nv,widthA,Elliptic.widthB,scaleA,scaleB,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  ring

lemma Branch.sheet (h : Branch X z) (hs : System M X) :
    Sheet (nv X z) (gb X) (slope X z) (defect X z) := by
  have hu : IsUnit (nv X z ⬝ᵥ nv X z) := by rw [h.width hs]; exact h.nonzero hs
  obtain ⟨t,ht⟩ := (two p).exists_right_inv
  refine Elliptic.sheet (m:=t*widthA X z) hu
    (skew (f:=emb p X.a) (g:=emb p X.b) rfl rfl (h.grad hs)) ?_
  rw [h.width hs,h.rad_grad hs,h.widthB_eq hs,← mul_assoc,ht,one_mul,neg_smul,sub_eq_add_neg]

lemma Branch.dagger (h : Branch X z) (hs : System M X) (hL : Ray (nv X z) (gb X) L) :
    defect X z * hess (emb p X.b) L L +
      (along L (defect X z)+defect X z^2*(L ⬝ᵥ gb X))*(L ⬝ᵥ gb X) = 0 :=
  derivative_test (h.sheet hs) hL

end Heat.Helmholtz.Elliptic
