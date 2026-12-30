module

public import Heat.Helmholtz.ShapeCayley

@[expose] public section

/-! The flat Riccati equation evaluates the second trace invariant from the scalar drift law. -/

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

lemma tangent_jacobi (hc : Closed N) (hn : N ⬝ᵥ N = 1) :
    Tangent N (jacobi N) := by
  refine ⟨hc,?_⟩
  apply dotProduct_eq_zero_iff.mp
  intro A
  change move N N ⬝ᵥ A = 0
  rw [hc]
  have he := along_norm A N
  rw [hn,along_one] at he
  exact (two p).mul_left_cancel (by rw [← he,mul_zero])

lemma Tangent.riccati (h : Tangent N (jacobi N)) :
    trace3 ((jacobi N).comp (jacobi N)) = -along N (divg N) := by
  have hh (i : Fin 3) : move (move (base p i) N) N i = -(along N (move (base p i) N i)) := by
    have he := Elliptic.flat (base p i) N N
    rw [show move N N = 0 from h.axis,move_base,sub_zero] at he
    have hz : move (base p i) 0 = (0 : V p) := funext fun _ => along_zero _
    rw [hz,zero_sub] at he
    exact congrFun he.symm i
  rw [divg_eq,along_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hh i

lemma Regular.tangent (h : Regular u) : Tangent (G u) (jacobi (G u)) :=
  tangent_jacobi (hess_symm u) h.potential.1

lemma Regular.trace (h : Regular u) (A : V p) :
    (2 : Q p) • move (move A (G u)) (G u) - (2*delta u) • move A (G u) =
      (-along (G u) (delta u) - delta u ^ 2) • plane (G u) A := by
  obtain ⟨P,R,q,hf⟩ := h.frame
  have he := hf.cayley h.tangent A
  rw [h.tangent.riccati,trace_jacobi] at he
  exact he

lemma twice_cancel {A B : V p} (h : (2 : Q p) • A = (2 : Q p) • B) : A = B := by
  funext i
  exact (two p).mul_left_cancel (congrFun h i)

lemma Regular.nilpotent (h : Regular u) (hz : delta u = 0) (A : V p) :
    move (move A (G u)) (G u) = 0 := by
  apply twice_cancel
  simpa only [hz,mul_zero,zero_smul,sub_zero,along_zero,zero_pow (by decide : 2 ≠ 0),
    neg_zero,smul_zero] using h.trace A

end Heat.Helmholtz.Elliptic
