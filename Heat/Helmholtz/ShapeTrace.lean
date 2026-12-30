module

public import Heat.Helmholtz.ShapePlane

@[expose] public section

/-! Computing the trace and principal matrix of a symmetric tensor tangent to the unit field. -/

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

variable {P R : V p} {α β γ : Q p}

variable {q : Q p} {J : Module.End (Q p) (V p)}

def jacobi (N : V p) : Module.End (Q p) (V p) where
  toFun A := move A N
  map_add' A B := move_add_left A B N
  map_smul' f A := move_smul_left A N f

def trace3 (J : Module.End (Q p) (V p)) := ∑ i, J (base p i) i

lemma trace_jacobi (N : V p) : trace3 (jacobi N) = divg N := (divg_eq N).symm

structure Tangent (N : V p) (J : Module.End (Q p) (V p)) : Prop where
  symmetric : ∀ A B, J A ⬝ᵥ B = J B ⬝ᵥ A
  axis : J N = 0

lemma Tangent.normal (h : Tangent N J) (A : V p) : J A ⬝ᵥ N = 0 := by
  rw [h.symmetric,h.axis,zero_dotProduct]

lemma Tangent.square (h : Tangent N J) : Tangent N (J.comp J) where
  symmetric A B := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,h.symmetric,h.symmetric (J B),dotProduct_comm]
  axis := by rw [LinearMap.comp_apply,h.axis,map_zero]

lemma PlaneFrame.apply (hf : PlaneFrame N P R q) (h : Tangent N J) (A : V p) :
    J A = (q*(A ⬝ᵥ P)) • J P + (q*(A ⬝ᵥ R)) • J R := by
  calc
    J A = J ((A ⬝ᵥ N) • N + (q*(A ⬝ᵥ P)) • P + (q*(A ⬝ᵥ R)) • R) :=
      congrArg J (hf.decompose A)
    _ = _ := by rw [map_add,map_add,map_smul,map_smul,map_smul,h.axis,smul_zero,zero_add]

lemma PlaneFrame.trace (hf : PlaneFrame N P R q) (h : Tangent N J) :
    trace3 J = q*(J P ⬝ᵥ P)+q*(J R ⬝ᵥ R) := by
  rw [trace3]
  have he (i : Fin 3) : J (base p i) i = q*(P i * J P i)+q*(R i * J R i) := by
    rw [hf.apply h,base_dot,base_dot]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [dotProduct_comm (J P),dotProduct_comm (J R)]
  rfl

lemma PlaneFrame.matrix (hf : PlaneFrame N P R q) (h : Tangent N J) :
    ∃ α β γ : Q p, J P = α • P + β • R ∧ J R = β • P + γ • R := by
  refine ⟨q*(J P ⬝ᵥ P),q*(J P ⬝ᵥ R),q*(J R ⬝ᵥ R),?_,?_⟩
  · simpa only [h.normal,zero_smul,zero_add] using hf.decompose (J P)
  simpa only [h.normal,zero_smul,zero_add,h.symmetric R P] using hf.decompose (J R)

end Heat.Helmholtz.Elliptic
