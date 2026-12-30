module

public import Heat.Helmholtz.Descent

@[expose] public section

/-! A canonical straight section through the centre of a ball.  The section
never leaves the ball because distance is 1-Lipschitz in the Euclidean norm. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {A : Support} {d u v x p : Point} {R : ℝ}

lemma dot_nonneg (u : Point) : 0 ≤ u ⬝ᵥ u := by
  by_cases hu : u = 0
  · simp [hu]
  exact (dot_pos hu).le

lemma norm_difference_le (u v : Point) :
    (√(u ⬝ᵥ u) - √(v ⬝ᵥ v)) ^ 2 ≤ (u-v) ⬝ᵥ (u-v) := by
  have h₀ : (u ⬝ᵥ v)^2 ≤ (√(u ⬝ᵥ u) * √(v ⬝ᵥ v)) ^ 2 := by
    have h := dot_nonneg (u ⨯₃ v)
    rw [cross_dot_cross,dotProduct_comm v u] at h
    rw [mul_pow,sq_sqrt (dot_nonneg u),sq_sqrt (dot_nonneg v)]
    nlinarith
  have h : u ⬝ᵥ v ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v) := by
    by_contra! h
    nlinarith [mul_nonneg (sqrt_nonneg (u ⬝ᵥ u)) (sqrt_nonneg (v ⬝ᵥ v))]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm v u]
  nlinarith [sq_sqrt (dot_nonneg u),sq_sqrt (dot_nonneg v)]

lemma proj_contract (hd : AxisDir d) (u : Point) :
    proj d u ⬝ᵥ proj d u ≤ u ⬝ᵥ u := by
  rw [proj_dot,proj_self hd,proj,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact sub_le_self _ (mul_self_nonneg _)

lemma in_ball : x ∈ ball p R ↔ 0 < R ∧ (x-p) ⬝ᵥ (x-p) < R ^ 2 := by
  simp only [ball,mem_inter_iff,mem_ofPred_eq,dot₃,Pi.sub_apply,pow_two]

namespace Support

lemma lipschitz (hv : A.Valid) (z : ℝ) (x y : Point) :
    (A.dist z x - A.dist z y)^2 ≤ (x-y) ⬝ᵥ (x-y) := by
  cases A with
  | plane d =>
    change d ⬝ᵥ d = 1 at hv
    have h := dot_nonneg (d ⨯₃ (x-y))
    rw [cross_dot_cross,hv,dotProduct_comm (x-y) d,dotProduct_sub d] at h
    simp only [dist]
    nlinarith
  | radial o d =>
    refine (norm_difference_le (proj d (x-o)) (proj d (y-o))).trans ?_
    rw [← proj_sub,sub_sub_sub_cancel_right]
    exact proj_contract hv _

def sectionAt (A : Support) (z : ℝ) (p : Point) (r : ℝ) :=
  p + (r - A.dist z p) • gradient (A.dist z) p

def retract (A : Support) (z : ℝ) (p : Point) := A.sectionAt z p ∘ A.dist z

lemma fixes (A : Support) (z : ℝ) (p : Point) : A.retract z p p = p := by
  simp [retract, sectionAt]

lemma analytic_section (A : Support) (z r : ℝ) (p : Point) :
    AnalyticAt ℝ (A.sectionAt z p) r := by
  apply ContDiffAt.analyticAt
  unfold sectionAt
  fun_prop

lemma analytic_retract (A : Support) (z : ℝ) (p : Point) (hn : A.field x ≠ 0) :
    AnalyticAt ℝ (A.retract z p) x :=
  (A.analytic_section z _ p).comp (A.anaDist hn z)

lemma retract_in_ball (hv : A.Valid) (z : ℝ) (hp : A.field p ≠ 0) (hx : x ∈ ball p R) :
    A.retract z p x ∈ ball p R := by
  obtain ⟨hr,hx⟩ := in_ball.mp hx
  apply in_ball.mpr
  refine ⟨hr,?_⟩
  simp only [retract, Function.comp_apply,sectionAt,add_sub_cancel_left,smul_dotProduct,
    dotProduct_smul,unit_grad hv hp,smul_eq_mul,mul_one]
  simpa only [pow_two] using ((lipschitz hv z x p).trans_lt hx)

lemma section_exact (hv : A.Valid) (z : ℝ) (hp : A.field p ≠ 0) (x : Point) :
    A.dist z (A.retract z p x) = A.dist z x := by
  cases A with
  | plane d =>
    change d ⬝ᵥ d = 1 at hv
    simp only [retract,Function.comp_apply,sectionAt,grad_plane]
    simp only [dist,dotProduct_add,
      dotProduct_smul,smul_eq_mul,hv]
    ring
  | radial o d =>
    let A := Support.radial o d
    let t := A.dist z
    let g := gradient t p
    have hd : AxisDir d := hv
    have hg : g = normalize (proj d (p-o)) := grad_radial hd hp z
    have hgp : proj d g = g := by rw [hg,normalize,proj_smul,proj_self hd]
    have he : t p • g = proj d (p-o) := by
      rw [hg]
      exact smul_inv_smul₀ (radial_pos hp z).ne' _
    have hq : proj d (A.retract z p x-o) = t x • g := by
      change proj d (p + (t x - t p) • g - o) = _
      rw [add_sub_right_comm,proj_add,proj_smul,hgp,sub_smul,he,add_sub_cancel]
    have hu : g ⬝ᵥ g = 1 := unit_grad (A := A) hv hp z
    change √(proj d (A.retract z p x-o) ⬝ᵥ proj d (A.retract z p x-o)) = t x
    have hn : 0 ≤ t x := sqrt_nonneg _
    rw [hq,smul_dotProduct,dotProduct_smul,hu,smul_eq_mul,smul_eq_mul,mul_one,← sq,
      sqrt_sq hn]

end Support

end Heat.Helmholtz
