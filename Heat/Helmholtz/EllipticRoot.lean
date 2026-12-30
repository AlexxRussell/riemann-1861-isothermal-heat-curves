module

public import Heat.Helmholtz.EllipticMaps

@[expose] public section

/-! A simple characteristic on the two-dimensional label space. -/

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

def row (F : Rows p) (i j : ℕ) := emb p (F i j)
def ga (X : Model p) := G (emb p X.a)
def gb (X : Model p) := G (emb p X.b)
def nv (X : Model p) (z : Q p) := ga X + z • gb X
def rad (X : Model p) (z : Q p) := row X.C 0 0 + 2*z*row X.D 0 0
def gap (X : Model p) (z : Q p) := 2*(z+row X.V 0 0)
def other (X : Model p) (z : Q p) := -2*row X.V 0 0 - z
def coefA (X : Model p) (z : Q p) := row X.U 1 0 + 2*z*row X.V 1 0
def coefB (X : Model p) (z : Q p) := row X.U 0 1 + 2*z*row X.V 0 1

structure Branch (X : Model p) (z : Q p) : Prop where
  root : z^2+2*row X.V 0 0*z+row X.U 0 0 = 0
  simple : IsUnit (gap X z)

lemma value_ga (X : Model p) : value (ga X) = vec (Roots.axisA X) := ev_real _
lemma value_gb (X : Model p) : value (gb X) = vec (Roots.axisB X) := ev_real _

lemma value_nv (X : Model p) (z : Q p) : value (nv X z) = Roots.normal X (ev p z) := by
  rw [nv,value_add,value_smul,value_ga,value_gb]
  rfl

lemma ev_row (F : Rows p) (i j : ℕ) : ev p (row F i j) = ↑(Roots.coeff F i j) := ev_emb _
lemma ev_v (X : Model p) : ev p (row X.V 0 0) = ↑(Singular.pivot X) := ev_emb _

lemma ev_gap (X : Model p) (z : Q p) : ev p (gap X z) = ev p z - Roots.opp X (ev p z) := by
  rw [gap,map_mul,map_ofNat,map_add,ev_v,Roots.opp]
  ring

lemma Branch.point (h : Branch X z) : Roots.Root X (ev p z) := by
  have hh := congrArg (ev p) h.root
  rw [map_add,map_add,map_pow,map_mul,map_mul,map_ofNat,ev_v,ev_row,map_zero] at hh
  exact hh

lemma Branch.width (h : Branch X z) (hs : System M X) : nv X z ⬝ᵥ nv X z = rad X z := by
  simp only [nv,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    ga,gb,G_real,real_dot,dotProduct_comm (Line.grad X.b) (Line.grad X.a),
    hs.frame.first,hs.frame.mixed,hs.frame.last,map_add,map_mul,rad,row]
  have he := h.root
  unfold row at he
  linear_combination emb p X.t*he

lemma Branch.nonzero (h : Branch X z) (hs : System M X) : IsUnit (rad X z) := by
  apply unit
  rw [← h.width hs,value_dot,value_nv]
  exact h.point.radius_ne hs

lemma track {F : Rows p} (h : Recovery.Tracks X.a X.b F) (i j : ℕ) :
    G (row F i j) = row F (i+1) j • ga X + row F i (j+1) • gb X := by
  funext l
  simp only [row,ga,gb,G_emb,h i j,map_add,map_mul,Pi.smul_apply,smul_eq_mul,Pi.add_apply]

end Heat.Helmholtz.Elliptic
