module

public import Heat.Flows.Angles
public import Mathlib.Topology.Instances.Matrix
public import Heat.Pencil.Joint

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Choosing a real member of a symmetric pencil without a choice
of continuous eigenvectors. Write σ for the second elementary
symmetric function. When σ > 0, tr A · σ - det A is the product of
the three pair sums. It cannot vanish there. Replacing σ by its
positive part gives an odd continuous test detecting precisely a
singular form with the remaining two eigenvalues of opposite
weak signs. -/

namespace Quadratic.Pencil

def sigma (M : Mat) : ℝ := (trace M ^ 2 - trace (M * M)) / 2

def score (M : Mat) : ℝ := trace M * max (sigma M) 0 - det M

theorem score_cont : Continuous score := by
  have h : Continuous (fun M : Mat => trace M) := continuous_id.matrix_trace
  have h₂ : Continuous (fun M : Mat => trace (M * M)) :=
    (continuous_id.matrix_mul continuous_id).matrix_trace
  have hs : Continuous sigma := ((h.pow 2).sub h₂).div_const _
  exact (h.mul (hs.max continuous_const)).sub continuous_id.matrix_det

theorem score_neg (M : Mat) : score (-M) = -score M := by
  simp only [score,sigma,trace_neg,neg_mul_neg,neg_sq,det_neg,Fintype.card_fin]
  ring

lemma score_conj (M A : Mat) (ha : A * Aᵀ = 1) : score (Aᵀ * M * A) = score M := by
  have tr (B : Mat) : trace (Aᵀ * B * A) = trace B := by
    rw [trace_mul_cycle,ha,one_mul]
  have sq : Aᵀ * M * A * (Aᵀ * M * A) = Aᵀ * (M * M) * A := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ A Aᵀ,ha,Matrix.mul_one]
  have hd : det A * det Aᵀ = 1 := by rw [← det_mul,ha,det_one]
  have h : det (Aᵀ * M * A) = det M := by
    rw [det_mul,det_mul,mul_comm _ (det A),← mul_assoc,hd,one_mul]
  rw [score,score,sigma,sigma,tr,sq,tr,h]

theorem pencil_root (M N : Mat) :
    ∃ r s : ℝ, r^2+s^2 = 1 ∧ score (r • M+s • N) = 0 := by
  let g (t : ℝ) := cos t • M+sin t • N
  have hc : Continuous g :=
    (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)
  obtain ⟨t,ht⟩ := Axis.root_of_endpoints pi_pos.le (score_cont.comp hc)
    (by simp [g,score_neg])
  exact ⟨cos t,sin t,cos_sq_add_sin_sq _,ht⟩


lemma score_diag (x : Point) :
    score (diagonal x) = (x 0+x 1+x 2) * max (x 0*x 1+x 1*x 2+x 2*x 0) 0 -
      x 0*x 1*x 2 := by
  have hs : sigma (diagonal x) = x 0*x 1+x 1*x 2+x 2*x 0 := by
    simp only [sigma,trace_diagonal,diagonal_mul_diagonal,Fin.sum_univ_three]
    ring
  rw [score,hs,trace_diagonal,det_diagonal,Fin.sum_univ_three,Fin.prod_univ_three]

lemma spectral_zero {x y z : ℝ}
    (h : (x+y+z) * max (x*y+y*z+z*x) 0 - x*y*z = 0) :
    x*y*z = 0 ∧ x*y+y*z+z*x ≤ 0 := by
  rcases le_or_gt (x*y+y*z+z*x) 0 with he|he
  · rw [max_eq_right he] at h
    exact ⟨by linarith,he⟩
  rw [max_eq_left he.le] at h
  have hz : (x+y)*(y+z)*(z+x) = 0 := by linear_combination h
  exfalso
  rcases mul_eq_zero.mp hz with h₀|h₀
  · rcases mul_eq_zero.mp h₀ with h₁|h₁
    · rw [show y = -x by linarith] at he
      nlinarith [sq_nonneg x]
    rw [show z = -y by linarith] at he
    nlinarith [sq_nonneg y]
  rw [show z = -x by linarith] at he
  nlinarith [sq_nonneg x]

theorem diagonal_zero (x : Point) (h : score (diagonal x) = 0) :
    (x 2 = 0 ∧ x 0*x 1 ≤ 0) ∨ (x 1 = 0 ∧ x 0*x 2 ≤ 0) ∨
      (x 0 = 0 ∧ x 1*x 2 ≤ 0) := by
  rw [score_diag] at h
  obtain ⟨h₁,h₂⟩ := spectral_zero h
  rcases mul_eq_zero.mp h₁ with h'|h'
  · rcases mul_eq_zero.mp h' with he|he
    · exact Or.inr (Or.inr ⟨he,by simpa [he] using h₂⟩)
    exact Or.inr (Or.inl ⟨he,by simpa [he,mul_comm] using h₂⟩)
  exact Or.inl ⟨h',by simpa [h'] using h₂⟩

end Quadratic.Pencil
end Heat.Flows
