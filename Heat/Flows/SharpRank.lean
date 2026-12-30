module

public import Heat.Flows.SharpTaylor

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


lemma degree_eval {V : Point → Point}
    (h : ∀ r, V (line p x r) = V p + r • (V x - V p)) :
    degreeThree p x (evaluate a b c V) := by
  have he (i : Fin 3) (r : ℝ) : V (line p x r) i = V p i + r*(V x i-V p i) := by
    rw [h];rfl
  have term (i j k : Fin 3) (l : ℝ) :=
    degreeThree.term (f := fun y => V y i) _ _ (he i) l j k
  exact (((term 0 1 2 b).add (term 1 0 2 (a*c))).add (term 2 0 1 a)).scale 8

lemma degree_left (a b c : ℝ) (d w p x : Point) :
    degreeThree p x (evaluate a b c (lhs a b d w)) := by
  apply degree_eval
  intro r
  apply three_coords <;>
    simp [lhs,line] <;> ring

lemma degree_right (a b c : ℝ) (d w p x : Point) :
    degreeThree p x (evaluate a b c (rhs c d w)) := by
  apply degree_eval
  intro r
  apply three_coords <;>
    simp [rhs,line] <;> ring

def probe (p : Point) (g : Point → Labels) (x : Point) (i : Fin 2) :=
  taylor p x (fun y => g y i)

theorem reconstruction (a b c : ℝ) (d w p : Point) :
    probe p (rows (X a b) (Y c) d w) = rows (X a b) (Y c) d w := by
  rw [rows_formula]
  funext x i
  fin_cases i
  · exact (degree_left a b c d w p x).value
  · exact (degree_right a b c d w p x).value

/-- Each of six independent rows is a combination of derivatives of
order at most three of the symmetry test at the prescribed point p. -/
theorem killing_rank (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (p : Point) :
    ∃ M : Params →ₗ[ℝ] Fin 6 → ℝ, Module.finrank ℝ (LinearMap.range M) = 6 ∧
      ∀ d w, M (d,w) = sample (probe p (rows (X a b) (Y c) d w)) := by
  refine ⟨six a b c,?_,fun d w => ?_⟩
  · rw [LinearMap.finrank_range_of_inj (six_inj ha hb hc)]
    norm_num [Params,Point]
  rw [reconstruction]
  rfl

end Sharp
end Heat.Flows
