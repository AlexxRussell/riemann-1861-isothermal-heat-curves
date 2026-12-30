module

public import Heat.Flows.TransverseTerms

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {b c e f m n u v w : ℝ}

lemma transverse_face (h : Transverse b c e f m n u v w) (y z : ℝ) :
    face b c e f m n (b*y+c*z+u) (e*y+v) (f*z+w) = 0 := by
  have h₀ := congrFun (h 0 y z 1) 2
  simpa only [eqn,mul_zero,zero_mul,one_mul,zero_add,add_zero,face_eq,Pi.zero_apply] using h₀

lemma face_fourth {p q r s l : ℝ}
    (h : ∀ t : ℝ, -(p*t+q)^2 * ((l+r*t)*(p*t+q)+s*(r*t+u)) = 0) :
    p^3*r = 0 := by
  linear_combination -(h 2 - 4*h 1 + 6*h 0 - 4*h (-1) + h (-2))/24

lemma transverse_slope (h : Transverse b c e f m n u v w) (y z : ℝ) :
    (m*f*z-n*e*y)^3*(b*y+c*z) = 0 := by
  apply face_fourth (q := m*w-n*v) (s := m*n*(e-f)) (u := u) (l := b*m+c*n+u)
  intro t
  have he := transverse_face h (t*y) (t*z)
  unfold face at he
  rw [show (m*f*z-n*e*y)*t+(m*w-n*v) =
    m*(f*(t*z)+w)-n*(e*(t*y)+v) by ring]
  rw [show b*m+c*n+u+(b*y+c*z)*t = b*m+c*n+(b*(t*y)+c*(t*z)+u) by ring,
    show (b*y+c*z)*t+u = b*(t*y)+c*(t*z)+u by ring]
  exact he

lemma transverse_offsets (h : Transverse b c e f m n u v w)
    (ha : e*n ≠ 0 ∨ f*m ≠ 0) : b = 0 ∧ c = 0 ∧ u = 0 := by
  have h₁ := transverse_slope h 1 0
  have h₂ := transverse_slope h 0 1
  have h₃ := transverse_slope h 1 1
  simp only [mul_zero,mul_one,zero_add,add_zero,zero_sub,sub_zero] at h₁ h₂ h₃
  have hb : b = 0 ∧ c = 0 := by
    by_cases hn : n*e = 0
    · have hm : m*f ≠ 0 := by rw [mul_comm]; exact ha.resolve_left (by rwa [mul_comm,not_not])
      rw [hn,sub_zero] at h₃
      have hc := (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero 3 hm)
      exact ⟨by linarith [(mul_eq_zero.mp h₃).resolve_left (pow_ne_zero 3 hm)],hc⟩
    have hb := (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero 3 (neg_ne_zero.mpr hn))
    by_cases hm : m*f = 0
    · rw [hm,zero_sub] at h₃
      exact ⟨hb,by linarith [(mul_eq_zero.mp h₃).resolve_left (pow_ne_zero 3 (neg_ne_zero.mpr hn))]⟩
    exact ⟨hb,(mul_eq_zero.mp h₂).resolve_left (pow_ne_zero 3 hm)⟩
  obtain ⟨rfl,rfl⟩ := hb
  have hv (y z : ℝ) : (m*f*z-n*e*y)^3*u = 0 := by
    have hz (t : ℝ) := transverse_face h (t*y) (t*z)
    simp only [face,zero_mul,zero_add] at hz
    linear_combination -(hz 2 - 3*hz 1 + 3*hz 0 - hz (-1))/6
  refine ⟨rfl,rfl,?_⟩
  rcases ha with he|hf
  · have h₀ := hv 1 0
    rw [mul_zero,mul_one,zero_sub,mul_comm n e] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero 3 (neg_ne_zero.mpr he))
  · have h₀ := hv 0 1
    rw [mul_zero,mul_one,sub_zero,mul_comm m f] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero 3 hf)

end Quadratic.Axis
end Heat.Flows
