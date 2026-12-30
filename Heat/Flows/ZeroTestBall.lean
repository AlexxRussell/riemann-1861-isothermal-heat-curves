module

public import Heat.Flows.ZeroTestWeights
public import Heat.Flows.Bounds
public import Heat.Flows.Glue

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace ZeroTest
open MeasureTheory
open scoped ENNReal ContDiff

variable {B D : Set Point} {p : Point} {r : ℝ} {T : Scalar}

variable {q : Point} {c : ℕ → Scalar}

/-- The closed Euclidean balls of radii r (1 - 1/(n+2)), constructed
in the coordinate model without confusing the product norm with the
physical radius. -/
def radius (r : ℝ) (n : ℕ) := r - r / ((n:ℝ) + 2)

def balls (q : Point) (r : ℝ) (n : ℕ) := closure (ball q (radius r n))

lemma radius_bounds (hr : 0 < r) (n : ℕ) : 0 < radius r n ∧ radius r n < r := by
  have hh : 1 < (n:ℝ) + 2 := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨sub_pos.mpr (div_lt_self hr hh),sub_lt_self _ (by positivity)⟩

lemma radius_mono (hr : 0 < r) : Monotone (radius r) := by
  intro i j h
  exact sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)) _

lemma radius_limit (r : ℝ) : Tendsto (radius r) atTop (𝓝 r) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  unfold radius
  simpa using (tendsto_const_nhds (x := r)).sub
    ((tendsto_const_nhds (x := r)).div_atTop hh)

theorem exhaustion (q : Point) (hr : 0 < r) : Exhaustion (ball q r) (balls q r) where
  compact n := (bounded_physical_ball _ _).isCompact_closure
  convex n := (convex_physical_ball _ _).closure
  inside n := by
    let S := {y : Point | (y 0-q 0)^2+(y 1-q 1)^2+(y 2-q 2)^2 ≤ radius r n ^ 2}
    have hh : IsClosed S := isClosed_le (by fun_prop) continuous_const
    have hs : ball q (radius r n) ⊆ S := by
      intro y hy
      change (y 0-q 0)^2+(y 1-q 1)^2+(y 2-q 2)^2 ≤ radius r n ^ 2
      exact le_of_lt hy.2
    have ht := radius_bounds hr n
    intro x hx
    have hx' : (x 0-q 0)^2+(x 1-q 1)^2+(x 2-q 2)^2 ≤ radius r n ^ 2 := closure_minimal hs hh hx
    exact ⟨hr,hx'.trans_lt ((sq_lt_sq₀ ht.1.le hr.le).mpr ht.2)⟩
  mono := by
    intro i j hij
    apply closure_mono
    exact fun _ hx => ⟨(radius_bounds hr j).1,lt_of_lt_of_le hx.2
      (pow_le_pow_left₀ (radius_bounds hr i).1.le (radius_mono hr hij) 2)⟩
  cover := by
    intro x hx
    have hd : (x 0-q 0)^2+(x 1-q 1)^2+(x 2-q 2)^2 < r^2 := hx.2
    obtain ⟨j,hj⟩ := (((radius_limit r).pow 2).eventually (lt_mem_nhds hd)).exists
    have hm : x ∈ ball q (radius r j) := ⟨(radius_bounds hr j).1,hj⟩
    exact ⟨j,mem_interior_iff_mem_nhds.mpr
      (mem_of_superset ((open_ball _ _).mem_nhds hm) subset_closure)⟩

theorem integral_test (hr : 0 < r) (hc : ∀ j, ContDiffOn ℝ 1 (c j) (ball q r)) :
    (∀ x ∈ ball q r, ∃ j, c j x ≠ 0) ↔
    ∀ n, (∫⁻ x in balls q r n, density (total (balls q r) c) x) < ⊤ :=
  criterion (exhaustion q hr) (fun j _ hx => (hc j).contDiffAt ((open_ball _ _).mem_nhds hx))

end ZeroTest
end Heat.Flows
