module

public import Heat.Helmholtz.WitnessCylinderModes

@[expose] public section

/-! Scale the three exponential coordinates along the common fibre. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Cylinder

def K (p : Point) := 2 * L p * Y p * Z p
def S (p : Point) := K p * (Z p - Y p)
def R (p : Point) := (X p - Y p) * (X p - Z p)
def P (p : Point) := 2 * (3 * R p - 4)
def Q (p : Point) := 4 * (4 * A p * R p - 8 * X p)
def H (p : Point) := 6 * X p - 2 * A p

lemma alongX : Along (tangent A B) X S := by
  let h := Along.coord (tangent A B) 0
  have hn : Along (tangent A B) (fun p => -p 0) (fun p => -(tangent A B p 0)) := by
    simpa only [neg_mul,one_mul] using (h.times (-1))
  apply (h.exp.add hn.exp).change
  intro p
  rw [S,K,L,tangent,dA.grad,dB.grad,cross_apply]
  simp only [Matrix.cons_val]
  ring

lemma y : Along (tangent A B) Y (fun p => K p * (X p - Z p)) := by
  apply (Along.coord (tangent A B) 1).exp.change
  intro p
  rw [K,tangent,dA.grad,dB.grad,cross_apply]
  simp only [Matrix.cons_val,Y]
  ring

lemma z : Along (tangent A B) Z (fun p => K p * (Y p - X p)) := by
  apply (Along.coord (tangent A B) 2).exp.change
  intro p
  rw [K,tangent,dA.grad,dB.grad,cross_apply]
  simp only [Matrix.cons_val,Z]
  ring

lemma base : Along (tangent A B) A (fun _ => 0) :=
  ((alongX.add y).add z).change fun p => by rw [S];ring

lemma difference : Along (tangent A B) R (fun p => S p * H p) :=
  ((alongX.sub y).mul (alongX.sub z)).change fun p => by rw [H,A,S];ring

lemma first_slope : Along (tangent A B) P (fun p => S p * (6 * H p)) :=
  (((difference.times 3).sub (Along.const _ 4)).times 2).change fun p => by ring

lemma second_slope : Along (tangent A B) Q (fun p => S p * (16 * A p * H p - 32)) :=
  ((((base.times 4).mul difference).sub (alongX.times 8)).times 4).change fun p => by ring

end Cylinder

end Heat.Helmholtz.Witness
