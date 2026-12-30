module

public import Heat.Flows.TransverseOffsets

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {b c e f m n u v w : ℝ}

lemma transverse_constant (h : Transverse b c e f m n u v w)
    (he : e*n = 0) (hf : f*m = 0) (hw : m*w-n*v ≠ 0) :
    b = 0 ∧ c = 0 ∧ u = 0 := by
  have h₀ (y z : ℝ) : b*m+c*n+(b*y+c*z+u) = 0 := by
    have hx := transverse_face h y z
    have hj : m*(f*z+w)-n*(e*y+v) = m*w-n*v := by linear_combination z*hf - y*he
    have hh : m*n*(e-f) = 0 := by linear_combination m*he-n*hf
    simp only [face,hj,hh,zero_mul,add_zero] at hx
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero 2 hw)))).resolve_right hw
  have hb : b = 0 := by linarith [h₀ 0 0,h₀ 1 0]
  have hc : c = 0 := by linarith [h₀ 0 0,h₀ 0 1]
  subst b c
  exact ⟨rfl,rfl,by simpa using h₀ 0 0⟩

lemma transverse_hidden (h : Transverse b c e f m n u v w)
    (he : e*n = 0) (hf : f*m = 0) (hw : m*w-n*v = 0) :
    b*n = c*m := by
  by_contra hn
  have hd := sub_ne_zero.mpr hn
  have h₀ (T : ℝ) : detour b c e f m n v w T = 0 := by
    let s := (T-u)/(b*n-c*m)
    have hx := congrFun (h 1 (n*s) (-m*s) 1) 1
    have ht : b*(n*s)+c*(-m*s)+u = T := by
      have heq : (b*n-c*m)*s = T-u := mul_div_cancel₀ _ hd
      linarith only [heq]
    have hf' : f*(-m*s) = 0 := by linear_combination -s*hf
    have he' : e*(n*s) = 0 := by linear_combination s*he
    simp only [eqn,zero_mul,mul_zero,one_mul,mul_one,ht,hf',he',zero_add,add_zero] at hx
    exact hx
  have h₁ := detour_eq b c e f m n v w
  have hj : n*v-m*w = 0 := by linarith
  simp [h₀,leading,hj,he,hf,hd] at h₁

theorem transverse_diagonal (h : Transverse b c e f m n u v w) :
    (b = 0 ∧ c = 0 ∧ u = 0) ∨ (e*n = 0 ∧ f*m = 0 ∧ m*w = n*v ∧ b*n = c*m) := by
  by_cases ha : e*n ≠ 0 ∨ f*m ≠ 0
  · exact Or.inl (transverse_offsets h ha)
  push Not at ha
  by_cases hw : m*w-n*v = 0
  · exact Or.inr ⟨ha.1,ha.2,sub_eq_zero.mp hw,transverse_hidden h ha.1 ha.2 hw⟩
  exact Or.inl (transverse_constant h ha.1 ha.2 hw)

end Quadratic.Axis
end Heat.Flows
