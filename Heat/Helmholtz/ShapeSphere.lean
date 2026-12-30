module

public import Heat.Helmholtz.ShapeFocal

@[expose] public section

/-! The envelope of an arbitrary holomorphic null curve gives a squared-distance solution with spherical drift. -/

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

def SphericalNormal (u : Q p) :=
  ∃ (ι z : Q p) (A : V p), Orientation ι ∧ Curve ι z A ∧
    (spatial p - A) ⬝ᵥ ruling ι z = 0 ∧ IsUnit (rootFactor ι z A) ∧
    u^2 = (spatial p - A) ⬝ᵥ (spatial p - A)

theorem Regular.spherical (h : Regular u) (hu : IsUnit u) (hd : u*delta u = 2) :
    SphericalNormal u := by
  obtain ⟨ι,z,hr,he⟩ := h.focal_ruling hu hd
  refine ⟨ι,z,center u,hr.orientation,he.curve hr.orientation hr.coordinate,hr.incident,
    hr.simple,?_⟩
  rw [center,sub_sub_cancel,smul_dotProduct,dotProduct_smul,h.potential.1,smul_eq_mul,
    smul_eq_mul,mul_one,sq]

lemma Curve.divg (h : Curve ι z A) (hr : RootEquation ι z A) : Elliptic.divg A = 0 := by
  obtain ⟨t,ht⟩ := h.parametric hr.orientation
  rw [Elliptic.divg]
  simp only [ht,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  change t*(ruling ι z ⬝ᵥ G z) = 0
  rw [hr.orthogonal,mul_zero]

theorem SphericalNormal.equations (h : SphericalNormal u) (hu : IsUnit u) :
    G u ⬝ᵥ G u = 1 ∧ u * delta u = 2 := by
  obtain ⟨ι,z,A,ho,hc,hr,_,he⟩ := h
  have hh := root_of_curve ho hc hr
  obtain ⟨t,ht⟩ := (hc.parametric ho).tangent
  have hv : u • G u = spatial p - A := by
    apply equal_vectors
    intro B
    have h₁ := congrArg (along B) he
    rw [along_sq,along_norm,move_sub,move_spatial,ht,sub_dotProduct,smul_dotProduct,
      dotProduct_comm (ruling ι z),hr,smul_zero,sub_zero,along] at h₁
    rw [dotProduct_smul,smul_eq_mul]
    apply (two p).mul_left_cancel
    linear_combination h₁
  have hs := distance_speed hu hv he
  refine ⟨hs,?_⟩
  rw [distance_trace hv hs,divg_sub,divg_spatial,hc.divg hh]
  ring

end Heat.Helmholtz.Elliptic
