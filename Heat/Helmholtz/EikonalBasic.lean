module

public import Heat.Helmholtz.EikonalClosed

@[expose] public section

/-! Basic complex fields along the common fibres and their closure properties. -/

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

def vert (X : Model p) := realV X.field
def Basic (X : Model p) (f : Q p) := along (vert X) f = 0
def time (X : Model p) := emb p X.t

lemma vert_eq (X : Model p) : vert X = ga X ⨯₃ gb X := by
  rw [ga,gb,G_real,G_real,real_cross]
  rfl

lemma vert_ga (X : Model p) : vert X ⬝ᵥ ga X = 0 := by
  rw [vert_eq,dotProduct_comm,dot_self_cross]

lemma vert_gb (X : Model p) : vert X ⬝ᵥ gb X = 0 := by
  rw [vert_eq,dotProduct_comm,dot_cross_self]

lemma vert_nv (X : Model p) (z : Q p) : vert X ⬝ᵥ nv X z = 0 := by
  rw [nv,dotProduct_add,dotProduct_smul,vert_ga,vert_gb,smul_zero,add_zero]

lemma vert_area (hs : System M X) : IsUnit (vert X ⬝ᵥ vert X) := by
  rw [vert,real_dot]
  exact hs.frame.regular.map _

lemma vert_real (X : Model p) (a : germs p) :
    along (vert X) (emb p a) = emb p (Umbilic.walk X.field a) := by
  rw [along,vert,G_real,real_dot]
  rfl

lemma vert_rate (hs : System M X) : IsUnit (along (vert X) (time X)) := by
  rw [time,vert_real]
  exact hs.rate.map _

lemma Basic.embedded (ha : Umbilic.walk X.field a = 0) : Basic X (emb p a) := by
  rw [Basic,vert_real,ha,map_zero]

lemma Basic.row {F : Rows p} (h : Recovery.Tracks X.a X.b F) (i j : ℕ) :
    Basic X (Elliptic.row F i j) := Basic.embedded (Singular.kill_row h i j)

lemma Basic.add (hu : Basic X u) (hv : Basic X v) : Basic X (u+v) := by
  unfold Basic at *
  rw [along_add,hu,hv,add_zero]

lemma Basic.sub (hu : Basic X u) (hv : Basic X v) : Basic X (u-v) := by
  unfold Basic at *
  rw [along_sub,hu,hv,sub_self]

lemma Basic.neg (hu : Basic X u) : Basic X (-u) := by
  unfold Basic at *
  rw [along_neg,hu,neg_zero]

lemma Basic.mul (hu : Basic X u) (hv : Basic X v) : Basic X (u*v) := by
  unfold Basic at *
  rw [along_mul,hu,hv,mul_zero,zero_mul,add_zero]

lemma Basic.cancel (hu : Basic X u) (he : IsUnit u) (hv : Basic X (u*v)) :
    Basic X v := by
  unfold Basic at *
  rw [along_mul,hu,zero_mul,zero_add] at hv
  exact he.mul_left_cancel (by rw [hv,mul_zero])

lemma Basic.two (X : Model p) : Basic X 2 := along_two _
lemma Basic.half {f : Q p} (hf : Basic X (2*f)) : Basic X f :=
  (Basic.two X).cancel (Elliptic.two p) hf

lemma Basic.span (hg : G g = u • nv X z + v • gb X) : Basic X g := by
  rw [Basic,along,hg,dotProduct_add,dotProduct_smul,dotProduct_smul,vert_nv,vert_gb,
    smul_zero,smul_zero,add_zero]

end Heat.Helmholtz.Elliptic
