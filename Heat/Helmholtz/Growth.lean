module

public import Heat.Helmholtz.GradBound
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! A radius test on real homogeneous Taylor coefficients. Its estimates use
the Euclidean radius of the ball and the ordinary operator norm on linear maps. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

abbrev Jets := FormalMultilinearSeries ℝ Point ℝ

def piece (P : Jets) (n : ℕ) := diag (P n)

def Growth (P : Jets) (R : ℝ) : Prop :=
  ∀ r ∈ Ioo 0 R, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ x ∈ ball 0 r, ‖piece P n x‖ ≤ M

variable {P : Jets} {x : Point} {R r s : ℝ}

lemma band_piece (P : Jets) (n : ℕ) : Band n (piece P n) := diag_band _

lemma piece_scale (P : Jets) (n : ℕ) (t : ℝ) (x : Point) :
    piece P n (t • x) = t^n * piece P n x := by
  simpa [piece,diag,smul_eq_mul] using
    (P n).map_smul_univ (fun _ => t) (fun _ => x)

lemma ball_zero : x ∈ ball 0 R ↔ 0 < R ∧ x ⬝ᵥ x < R^2 := by
  simp [ball,dot₃,sq]

lemma ball_shrink (hx : x ∈ ball 0 R) :
    ∃ r ∈ Ioo 0 R, x ∈ ball 0 r := by
  obtain ⟨hp,hh⟩ := ball_zero.mp hx
  obtain ⟨r,h₁,h₂⟩ := exists_between (((sqrt_lt' hp).mpr hh) : √(x ⬝ᵥ x) < R)
  have hr := (sqrt_nonneg _).trans_lt h₁
  have he := (sqrt_lt' hr).mp h₁
  exact ⟨r,⟨hr,h₂⟩,ball_zero.mpr ⟨hr,he⟩⟩

lemma ball_enlarge (hx : x ∈ ball 0 r) (hs : 0 < s) :
    (r/s)⁻¹ • x ∈ ball 0 s := by
  obtain ⟨hr,hh⟩ := ball_zero.mp hx
  apply ball_zero.mpr
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,inv_div]
  refine ⟨hs,?_⟩
  calc
    _ < s / r * (s / r * r^2) := by gcongr
    _ = s^2 := by field_simp

lemma Growth.geometric (h : Growth P R) (hr : r ∈ Ioo 0 R) :
    ∃ M ρ : ℝ, 0 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n, ∀ x ∈ ball 0 r, ‖piece P n x‖ ≤ M * ρ ^ n := by
  obtain ⟨s,hs,hR⟩ := exists_between hr.2
  have hp := hr.1.trans hs
  obtain ⟨M,hM,he⟩ := h s ⟨hp,hR⟩
  have hρ := div_pos hr.1 hp
  refine ⟨M,r/s,hM,hρ,(div_lt_one hp).mpr hs,fun n x hx => ?_⟩
  have hd := piece_scale P n (r/s) ((r/s)⁻¹ • x)
  rw [smul_inv_smul₀ hρ.ne'] at hd
  rw [hd,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos hρ,mul_comm]
  exact mul_le_mul_of_nonneg_right (he n _ (ball_enlarge hx hp)) (pow_nonneg hρ.le _)

def Rapid (a : ℕ → ℝ) : Prop := ∀ k : ℕ, Summable fun n : ℕ => (n:ℝ)^k * a n

lemma rapid_geometric {ρ M : ℝ} (hρ : 0 < ρ) (h₁ : ρ < 1) :
    Rapid (fun n => M * ρ^n) := by
  intro k
  have hr : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos hρ]
  exact ((summable_pow_mul_geometric_of_norm_lt_one k hr).mul_left M).congr fun n => by ring

lemma Rapid.lower {a : ℕ → ℝ} (h : Rapid a) (δ : ℝ) : Rapid (fun n => cost n * a n / δ) := by
  intro k
  exact ((((h (k+2)).mul_left 2).add (h (k+1))).div_const δ).congr
    fun n => by dsimp [cost]; ring

lemma Rapid.sum {a : ℕ → ℝ} (h : Rapid a) : Summable a := by simpa using h 0

def firstD (P : Jets) (n : ℕ) := fderiv ℝ (piece P n)

def secondD (P : Jets) (n : ℕ) := fderiv ℝ (firstD P n)

structure Normal (P : Jets) (U : Set Point) (a b c : ℕ → ℝ) : Prop where
  sa : Summable a
  sb : Summable b
  sc : Summable c
  values : ∀ n, ∀ x ∈ U, ‖piece P n x‖ ≤ a n
  first : ∀ n, ∀ x ∈ U, ‖firstD P n x‖ ≤ b n
  second : ∀ n, ∀ x ∈ U, ‖secondD P n x‖ ≤ c n

theorem Growth.normal (h : Growth P R) (hx : x ∈ ball 0 R) :
    ∃ δ > 0, ∃ a b c, Normal P (Metric.ball x δ) a b c := by
  obtain ⟨r,hr,hx'⟩ := ball_shrink hx
  obtain ⟨M,ρ,hM,hρ,h₁,hb⟩ := h.geometric hr
  obtain ⟨ε,hε,hi⟩ := Metric.mem_nhds_iff.mp ((open_ball 0 r).mem_nhds hx')
  let δ := ε / 3
  have hp : 0 < δ := by unfold δ; positivity
  let a := fun n : ℕ => M * ρ ^ n
  have hs : Rapid a := rapid_geometric hρ h₁
  have hU : Metric.ball x δ ⊆ ball 0 r := (Metric.ball_subset_ball (by unfold δ; linarith)).trans hi
  have hl (n) (y) (hy : y ∈ Metric.ball x δ) (z) (hz : z ∈ Metric.closedBall y (δ+δ)) :
      ‖piece P n z‖ ≤ a n := by
    apply hb n z
    apply hi
    have he := (dist_triangle z y x).trans_lt (add_lt_add_of_le_of_lt hz hy)
    rw [Metric.mem_ball]
    unfold δ at he
    linarith
  refine ⟨δ,hp,_,_,_,hs.sum,(hs.lower δ).sum,((hs.lower δ).lower δ).sum,
    fun n _ hy => hb n _ (hU hy),?_,?_⟩
  · intro n y hy
    exact (band_piece P n).fderiv_le hp (mul_nonneg hM (pow_nonneg hρ.le n))
      (fun _ hz => hl n y hy _ (Metric.closedBall_subset_closedBall (by linarith : δ ≤ δ+δ) hz))
  intro n y hy
  exact (band_piece P n).hessian_le hp (mul_nonneg hM (pow_nonneg hρ.le n)) (hl n y hy)

end Heat.Helmholtz.Taylor
