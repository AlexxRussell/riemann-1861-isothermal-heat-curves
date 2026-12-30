module

public import Heat.Helmholtz.RayTransport

@[expose] public section

/-! The guard is exactly the geometric nondegeneracy condition at the marked point. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Realize (Domain Solution Preserves Starts Graph Send Transfer Augment extend)
variable {K : Type} {L : SystemN K} {z : K → Batch p}
  {o : Point} {y : K → ℝ} {t : K → germs o}

variable {D : Source p} {φ : Transfer s o}
  {U : Fin 3 → germs o} {a b c : germs o} {T : Coordinate n → germs o}

variable {A B C : Scalar} {μ ν σ : ℝ} {S : Set Point}

def Ordinary (A B C : Scalar) (o : Point) :=
  regular A B o ∧ regular B C o ∧ regular C A o ∧ wedge A B o ≠ 0

lemma area_at (hA : AnalyticAt ℝ A o) (hB : AnalyticAt ℝ B o) :
    evaluate o (area (Null.atPoint hA) (Null.atPoint hB)) ≠ 0 ↔ regular A B o := by
  rw [area,Singular.direction,Line.grad_at,Line.grad_at,Line.cross_pack,Line.dot_pack,
    Line.evaluate_at]
  change tangent A B o ⬝ᵥ tangent A B o ≠ 0 ↔ tangent A B o ≠ 0
  exact ⟨fun h hz => h (by rw [hz,zero_dotProduct]),fun h => (dot_pos h).ne'⟩

lemma minor_at (hA : AnalyticAt ℝ A o) (hB : AnalyticAt ℝ B o) :
    let W := minor (Null.atPoint hA) (Null.atPoint hB)
    evaluate o (W ⬝ᵥ W) ≠ 0 ↔ wedge A B o ≠ 0 := by
  dsimp only [minor]
  rw [Singular.along_at,Singular.second_at,Line.cross_pack,Line.dot_pack,Line.evaluate_at]
  change wedge A B o ⬝ᵥ wedge A B o ≠ 0 ↔ wedge A B o ≠ 0
  exact ⟨fun h hz => h (by rw [hz,zero_dotProduct]),fun h => (dot_pos h).ne'⟩

lemma detect {r : Fin 3 → germs o} (hA : AnalyticAt ℝ A o) (hB : AnalyticAt ℝ B o)
    (hC : AnalyticAt ℝ C o) (hr : evaluate o (r 0) = μ)
    (hs : evaluate o (r 1) = ν) (ht : evaluate o (r 2) = σ) :
    evaluate o (detector r ![Null.atPoint hA,Null.atPoint hB,Null.atPoint hC]) ≠ 0 ↔
      (μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ) ∧ Ordinary A B C o := by
  have hm := minor_at hA hB
  dsimp only at hm
  simp only [detector,Matrix.cons_val,map_mul,map_sub,hr,hs,ht,mul_ne_zero_iff,
    sub_ne_zero,area_at hA hB,area_at hB hC,area_at hC hA,hm,Ordinary,and_assoc]

end Ray

end Heat.Helmholtz.Rational
