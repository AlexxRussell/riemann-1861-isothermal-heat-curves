module

public import Heat.Helmholtz.EikonalGauge

@[expose] public section

/-! The defect is the sole obstruction to a closed normalized characteristic. -/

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

lemma Gauge.closed (h : Gauge X z f) (hs : System M X) : Closed (field X z f) := by
  obtain ⟨m,_,hm⟩ := h.grad_norm hs
  intro A B
  have hh := (h.sheet hs).skew A B
  simp only [field,move_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,along,hm,
    dotProduct_add,dotProduct_smul,dotProduct_comm (nv X z),hh]
  ring

lemma Gauge.ray (h : Gauge X z f) (hs : System M X) :
    UnitRay (field X z f) (gb X) (Elliptic.ray X z) := by
  have hx := h.isRay hs
  refine ⟨⟨hx.transverse,?_,hx.null,?_⟩,h.speed hs,h.closed hs⟩
  · rw [field,dotProduct_smul,hx.tangent,smul_zero]
  rw [field,move_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,hx.tangent,
    hx.asymptotic,smul_zero,smul_zero,add_zero]

lemma Gauge.bochner (h : Gauge X z f) (hs : System M X) :
    2 * along (field X z f) (divg (field X z f)) + divg (field X z f)^2 = 0 :=
  (h.ray hs).bochner

end Heat.Helmholtz.Elliptic
