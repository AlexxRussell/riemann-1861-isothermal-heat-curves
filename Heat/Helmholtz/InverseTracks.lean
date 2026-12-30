module

public import Heat.Helmholtz.InverseSelect

@[expose] public section

/-! Analyticity of the tangent symbol, the cubic and its first three directional derivatives as polynomial families. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {a b : Scalar} {T : Point → Point}

def spur (T : Point → Point) (y : Point) :=
  ∑ i, C (T y i : ℂ) * coord i

def bracket (a b : Scalar) (i j : ℕ) (y : Point) :=
  axisPower i a y * axisPower j b y - axisPower j a y * axisPower i b y

def run (a b : Scalar) : ℕ → Point → RingC
  | 0 => bracket a b 1 2
  | 1 => bracket a b 1 3
  | 2 => fun y => bracket a b 2 3 y + bracket a b 1 4 y
  | _ => fun y => bracket a b 2 4 y + (bracket a b 2 4 y + bracket a b 1 5 y)

lemma track_spur (h : AnalyticAt ℝ T p) : Tracks p (spur T) (stream 0 (pack h)) := by
  exact tracks_sum (F := fun i y => C (T y i : ℂ) * coord i)
    (fun i => (Tracks.scalar (anaCoord h i)).times (Tracks.fixed _))

lemma track_axis (h : AnalyticAt ℝ a p) (k : ℕ) :
    Tracks p (axisPower k a) (column k (Null.atPoint h)) := by
  induction k generalizing a with
  | zero => exact Tracks.scalar h
  | succ k ih =>
    change Tracks p (fun y => ∑ i, axisPower k (D (axis i) a) y * coord i) _
    rw [column]
    apply tracks_sum (F := fun i y => axisPower k (D (axis i) a) y * coord i)
    intro i
    rw [value]
    exact (ih (anaD h (axis i))).times (Tracks.fixed _)

lemma track_bracket (h : AnalyticAt ℝ a p) (k : AnalyticAt ℝ b p) (i j : ℕ) :
    Tracks p (bracket a b i j) (skew (Null.atPoint h) (Null.atPoint k) i j) :=
  ((track_axis h i).times (track_axis k j)).minus ((track_axis h j).times (track_axis k i))

lemma track_run (h : AnalyticAt ℝ a p) (k : AnalyticAt ℝ b p) (n : ℕ) (hn : n ≤ 3) :
    Tracks p (run a b n) (order (Null.atPoint h) (Null.atPoint k) n) := by
  interval_cases n
  · exact track_bracket h k 1 2
  · rw [order_one]; exact track_bracket h k 1 3
  · rw [order_two]; exact (track_bracket h k 2 3).plus (track_bracket h k 1 4)
  rw [order_three]
  exact (track_bracket h k 2 4).plus
    ((track_bracket h k 2 4).plus (track_bracket h k 1 5))

end Heat.Helmholtz.Invertible
