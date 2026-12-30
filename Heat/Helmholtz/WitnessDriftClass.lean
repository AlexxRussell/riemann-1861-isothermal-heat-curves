module

public import Heat.Helmholtz.WitnessDriftGram

@[expose] public section

/-! A nonzero curvature minor even though the mixed Gram entry and the affine drift both vanish. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Drift

lemma left_first : Along (tangent A B) (fun p => T p - B p^2 * R p) (fun p => S p * P p) :=
  (alongT.sub (alongB.sq.mul alongR)).change fun p => by rw [P];ring

lemma right_first :
    Along (tangent A B) (fun p => T p^2 + 3 * B p^2 - A p^2 * T p) (fun p => S p * Q p) :=
  ((alongT.sq.add (alongB.sq.times 3)).sub (alongA.sq.mul alongT)).change fun p => by rw [Q];ring

lemma left_second : Along (tangent A B) P (fun p => S p * (T p - B p^2 * R p)) :=
  (alongT.add (alongB.sq.mul alongR)).change fun _ => by ring

lemma right_second : Along (tangent A B) Q (fun p => S p * (4 * T p^2 - A p^2 * T p)) :=
  ((alongT.sq.times 2).sub (alongA.sq.mul alongT)).change fun _ => by ring

def mark : Point := ![0,π/2,0]

lemma mark_value : S mark = 2 := by
  rw [S,tangent,dA.grad,dB.grad,cross_apply]
  norm_num [E,T,mark]

lemma curved : wedge A B mark ≠ 0 := by
  refine (Slice.all anaA anaB).scaled (mem_univ mark) one_ne_zero
    (fun p _ => left_speed p) (fun p _ => right_speed p)
    left_first right_first left_second right_second ?_ ?_ ?_
  · intro p
    exact analyticAt_const.mul (anaCoord (anaTangent (anaA p) (anaB p)) 2)
  · rw [mark_value];norm_num
  rw [mark_value]
  norm_num [P,Q,A,B,T,E,mark]

lemma drift_zero (p : Point) : 1 * C p - (-1) * A p * B p - 2 * B p * A p = 0 := by
  unfold C
  ring

theorem family : Family A B C (-1) 2 1 := by
  refine ⟨⟨_,_,graph,⟨anaB,![π/2,π/2,0],?_⟩,⟨anaA,0,?_⟩⟩,mark,curved⟩ <;>
    norm_num [B,T,A,E]

end Drift

end Heat.Helmholtz.Witness
