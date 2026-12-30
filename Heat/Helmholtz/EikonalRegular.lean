module

public import Heat.Helmholtz.EikonalMetric

@[expose] public section

/-! Variable transverse speed is invariant under the regular change of labels. -/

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

lemma components {u₀ v₀ : germs p} {F : Rows p} (hF : Recovery.Tracks u₀ v₀ F) :
    Components u₀ v₀ (F 0 0) (F 1 0) (F 0 1) := by
  have hh (i j) : walk (direction u₀ v₀) (F i j) = 0 := by
    rw [hF.walk,Singular.direction_left,Singular.direction_right]
    ring
  exact ⟨Singular.track_grad hF 0 0,hh 1 0,hh 0 1⟩

lemma speed_rate {r s : germs p} (h : Potential u)
    (ha : Components u.re u.im a r s) :
    walk (transverse u) (Umbilic.speed a) =
      (r*r+s*s)*walk (transverse u) (Umbilic.speed u.im) := by
  have hh : Umbilic.speed a = _ := ha.product ha h.orthogonal
  rw [hh,h.speed]
  simp only [transverse,Umbilic.walk_add,Umbilic.walk_mul,Singular.walk_one,ha.left,ha.right]
  ring

lemma Gauge.transversal (h : Gauge X z f) (hs : System M X) (he : G u = field X z f) :
    IsUnit (transverse u ⬝ᵥ transverse u) := by
  rw [transverse,h.direction hs he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact (h.jac_unit hs).mul ((h.jac_unit hs).mul hs.frame.regular)

lemma Gauge.regular (h : Gauge X z f) (hs : System M X) (he : G u = field X z f)
    (hp : Potential u) : Regular u := by
  have hr := h.transversal hs he
  have hb : walk (transverse u) X.b = 0 := by
    rw [transverse,h.direction hs he,Singular.walk_scalar,Singular.kill_b,mul_zero]
  obtain ⟨F,hF,hv⟩ := Singular.rows_of_basic hr hb
  have hm : IsUnit (walk (transverse u) (Umbilic.speed X.b)) := by
    rw [transverse,h.direction hs he,Singular.walk_scalar]
    exact (h.jac_unit hs).mul hs.rate
  have hk := Elliptic.components hF
  rw [hv] at hk
  rw [speed_rate hp hk] at hm
  exact ⟨hp,hr,isUnit_of_mul_isUnit_right hm⟩

end Heat.Helmholtz.Elliptic
