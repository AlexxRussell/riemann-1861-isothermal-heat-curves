module

public import Heat.Helmholtz.ShapeSimple

@[expose] public section

/-! A spherical-drift potential generates a moving holomorphic null center and is obtained from its simple envelope. -/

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

lemma UnitRay.focal (h : UnitRay (G u) B L) (hd : u*delta u = 2) :
    ∃ t : Q p, ∀ A, move A (center u) = (t*(A ⬝ᵥ L)) • L := by
  obtain ⟨k,t,hs⟩ := h.shape
  have hz : u*k = 1 := by
    apply (two p).mul_left_cancel
    rw [delta,h.trace hs] at hd
    linear_combination hd
  refine ⟨-u*t,fun A => ?_⟩
  rw [move_center,hs,smul_add,smul_smul,hz,one_smul,smul_smul]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Regular.focal_ruling (h : Regular u) (hu : IsUnit u) (hd : u*delta u = 2) :
    ∃ ι z, RootEquation ι z (center u) ∧ Parametric ι z (center u) := by
  let L := move (vertical u) (center u)
  have hr : UnitRay (G u) (testVector u) L := h.focal_ray hu hd
  obtain ⟨ι,z,k,ho,hk,he⟩ := choose_ruling (ray_nonzero hr.transverse) hr.null
  obtain ⟨t,ht⟩ := hr.focal hd
  obtain ⟨j,hj⟩ := hk.exists_left_inv
  have hz : L = j • ruling ι z := by rw [he,smul_smul,hj,one_smul]
  have hm (A : V p) : move A (center u) = ((t*j*j)*(A ⬝ᵥ ruling ι z)) • ruling ι z := by
    rw [ht,hz,dotProduct_smul,smul_eq_mul,smul_smul]
    congr 1
    ring
  have hc : RootEquation ι z (center u) := by
    refine ⟨ho,?_,fun A => ?_⟩
    · rw [center,sub_sub_cancel,he,smul_dotProduct,dotProduct_smul,dotProduct_comm,hr.tangent,
        smul_zero,smul_zero]
    rw [hm,smul_dotProduct,ho.null,smul_zero]
  refine ⟨ι,z,hc,(t*j*j)*(-rootFactor ι z (center u)),fun i => ?_⟩
  apply equal_vectors
  intro A
  have hv := congrFun (hm A) i
  rw [move,along,Pi.smul_apply,smul_eq_mul] at hv
  rw [hv,dotProduct_smul,smul_eq_mul,hc.differential,dotProduct_smul,smul_eq_mul,
    Pi.smul_apply,smul_eq_mul]
  ring

end Heat.Helmholtz.Elliptic
