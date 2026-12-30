module

public import Heat.Helmholtz.RecoveryFibre
public import Heat.Helmholtz.ProfileJet
public import Heat.Helmholtz.SymbolChain
public import Heat.Helmholtz.UmbilicReal

@[expose] public section

/-! Analytic label germs supply the rows of actual normalized systems. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

open Fiber (Ordinary NormalizedLine Submersion profileData FlowEquation)

variable {p : Point} {a b c d e f : Scalar} {C D P Q : Labels → Point}
  {W : Labels → Labels} {F G : Labels → ℝ} {μ ν σ : ℝ} {z : Labels}

def pull (h : Submersion a b p) (u : Bivariate.germs (pair a b p)) : germs p :=
  Null.atPoint (((Bivariate.rep u).choose_spec.choose).comp h.pair_ana)

lemma pull_at (h : Submersion a b p) (hf : AnalyticAt ℝ F (pair a b p)) :
    pull h (Bivariate.atPoint hf) = Null.atPoint (hf.comp h.pair_ana) := by
  rw [pull,eq_iff]
  have he := (Bivariate.eq_iff _ hf).mp (Bivariate.rep (Bivariate.atPoint hf)).choose_spec.choose_spec
  exact h.pair_cont.eventually he

lemma pull_diff (h : Submersion a b p) (u : Bivariate.germs (pair a b p)) (i : Fin 3) :
    Line.grad (pull h u) i = pull h (Bivariate.X u) * Line.grad (Null.atPoint h.aa) i +
      pull h (Bivariate.Y u) * Line.grad (Null.atPoint h.ab) i := by
  obtain ⟨F,hf,rfl⟩ := Bivariate.rep u
  rw [pull_at,Line.grad,value,Bivariate.X,Bivariate.Y,Bivariate.value,Bivariate.value,pull_at,pull_at]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [h.near,h.pair_cont.eventually hf.eventually_analyticAt] with y hy hyf
  exact Symbol.d_pair hy.aa hy.ab hyf (axis i)

def binary (u : Bivariate.germs z) (i j : ℕ) :=
  (Bivariate.X^[i]) ((Bivariate.Y^[j]) u)

lemma binary_X (u : Bivariate.germs z) (i j : ℕ) :
    Bivariate.X (binary u i j) = binary u (i+1) j :=
  (Function.iterate_succ_apply' _ _ _).symm

lemma binary_Y (u : Bivariate.germs z) (i j : ℕ) :
    Bivariate.Y (binary u i j) = binary u i (j+1) := by
  induction i with
  | zero => exact (Function.iterate_succ_apply' Bivariate.Y j u).symm
  | succ i ih => rw [←binary_X,Bivariate.yx,ih,binary_X]

def table (h : Submersion a b p) (hf : AnalyticAt ℝ F (pair a b p)) : Rows p :=
  fun i j => pull h (binary (Bivariate.atPoint hf) i j)

lemma table_tracks (h : Submersion a b p) (hf : AnalyticAt ℝ F (pair a b p)) :
    Tracks (Null.atPoint h.aa) (Null.atPoint h.ab) (table h hf) := by
  intro i j l
  simp only [table,pull_diff,binary_X,binary_Y]

lemma table_at (h : Submersion a b p) (hf : AnalyticAt ℝ F (pair a b p)) :
    table h hf 0 0 = Null.atPoint (hf.comp h.pair_ana) := pull_at h hf

lemma table_value (h : Submersion a b p) (hf : AnalyticAt ℝ F (pair a b p)) (i j : ℕ) :
    evaluate p (table h hf i j) =
      Fiber.Order.evaluate (pair a b p) (binary (Bivariate.atPoint hf) i j) := by
  unfold table
  generalize binary _ i j = u
  obtain ⟨G,hg,rfl⟩ := Bivariate.rep u
  rw [pull_at]
  rfl

end Heat.Helmholtz.Recovery
