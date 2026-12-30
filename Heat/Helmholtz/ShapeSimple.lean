module

public import Heat.Helmholtz.ShapeCurve

@[expose] public section

/-! The envelope equation has a simple root, whose differential is a nonzero multiple of the null direction. -/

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

open Flows.Hol (coords harmonicAt gradC)
open Bivariate (step)

variable {q : Labels} {j : ℂ → ℂ} {w₀ : ℂ} {R : Labels → ℝ} {σ : ℝ}

open Recovery (pull pull_at table table_at table_tracks binary)

variable {x y : Scalar} {d : ℂ → ℂ}

variable {ι : Q p} {F₀ F₁ F₂ : ℂ → ℂ}

def rootFactor (ι z : Q p) (A : V p) := (spatial p - A) ⬝ᵥ ruling' ι z

structure RootEquation (ι z : Q p) (A : V p) : Prop where
  orientation : Orientation ι
  incident : (spatial p - A) ⬝ᵥ ruling ι z = 0
  tangent : ∀ B, move B A ⬝ᵥ ruling ι z = 0

lemma RootEquation.differential (h : RootEquation ι z A) :
    ruling ι z = (-rootFactor ι z A) • G z := by
  apply equal_vectors
  intro B
  have he := along_dot B (spatial p-A) (ruling ι z)
  rw [h.incident,along_zero,move_sub,move_spatial,sub_dotProduct,h.tangent,sub_zero,
    h.orientation.variation,dotProduct_smul,smul_eq_mul] at he
  rw [dotProduct_smul,smul_eq_mul,rootFactor,← along]
  linear_combination -he

lemma RootEquation.simple (h : RootEquation ι z A) : IsUnit (rootFactor ι z A) := by
  apply unit
  intro he
  apply h.orientation.nonzero z
  rw [h.differential,value_smul,map_neg,he,neg_zero,zero_smul]

lemma RootEquation.coordinate (h : RootEquation ι z A) : ComplexCoordinate z := by
  have hu := h.simple.neg
  constructor
  · have he := h.orientation.null z
    rw [h.differential,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at he
    exact hu.mul_left_cancel (hu.mul_left_cancel (by rw [he,mul_zero,mul_zero]))
  intro hz
  apply h.orientation.nonzero z
  rw [h.differential,value_smul,hz,smul_zero]

lemma RootEquation.orthogonal (h : RootEquation ι z A) : ruling ι z ⬝ᵥ G z = 0 := by
  rw [h.differential,smul_dotProduct,h.coordinate.1,smul_zero]

lemma root_of_curve (ho : Orientation ι) (hc : Curve ι z A)
    (he : (spatial p - A) ⬝ᵥ ruling ι z = 0) : RootEquation ι z A := by
  obtain ⟨t,ht⟩ := (hc.parametric ho).tangent
  exact ⟨ho,he,fun B => by rw [ht,smul_dotProduct,ho.null,smul_zero]⟩

end Heat.Helmholtz.Elliptic
