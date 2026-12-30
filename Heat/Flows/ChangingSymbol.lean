module

public import Heat.Flows.Bivariate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Changing
open Bivariate
open scoped ContDiff


/-! The reduced heat operator in polar labels (θ,h). Subtracting the
equations on two sections gives constraint f = 0. A second application
to the time derivative forces the same equation on the Euler square. -/

variable {p : Labels}

def euler (f : germs p) := label p 1 * Y f
def evolution (f : germs p) := euler (euler f)
def constraint (f : germs p) := X (X f) + evolution f - Y (Y f)

lemma evolution_expand (f : germs p) :
    evolution f = label p 1 * label p 1 * Y (Y f) + label p 1 * Y f := by
  simp [evolution,euler]
  ring

lemma bracket (f : germs p) :
    evolution (constraint f) - constraint (evolution f) =
      4 * (euler (Y (Y f)) + Y (Y f)) := by
  simp [constraint,evolution,euler,yx]
  ring

lemma bracket_two (f : germs p) :
    Y (Y (constraint f)) - constraint (Y (Y f)) =
      4 * (euler (Y (Y f)) + Y (Y f)) := by
  simp [constraint,evolution,euler,yx]
  ring

lemma bracket_one (f : germs p) :
    euler (constraint f) - constraint (euler f) = 2 * Y (Y f) := by
  simp [constraint,evolution,euler,yx]
  ring

@[simp] lemma constraint_zero : constraint (0 : germs p) = 0 := by
  simp [constraint,evolution,euler]

@[simp] lemma euler_zero : euler (0 : germs p) = 0 := by simp [euler]

lemma constraint_neg (f : germs p) : constraint (-f) = -constraint f := by
  simp [constraint,evolution,euler]
  ring

lemma constraint_scale (f : germs p) (r : ℝ) :
    constraint (scalar p r * f) = scalar p r * constraint f := by
  simp [constraint,evolution,euler]
  ring

lemma vanish (f : germs p) (hc : constraint f = 0) (he : constraint (evolution f) = 0) :
    Y (Y f) = 0 := by
  let a := Y (Y f)
  have h₁ : 4 * (euler a + a) = 0 := by
    rw [show a = Y (Y f) from rfl,← bracket,hc,he]
    simp [evolution]
  have h₂ : constraint a = 0 := by
    have h := bracket_two f
    rw [hc,← show a = Y (Y f) from rfl,h₁] at h
    simpa using h
  have h₃ : euler a = -a := eq_neg_of_add_eq_zero_left (four_cancel h₁)
  have h₄ : Y (Y a) = 0 := by
    apply two_cancel
    rw [← bracket_one,h₂,h₃,constraint_neg,h₂]
    simp
  have hd : evolution a = -euler a := by
    exact (congrArg euler h₃).trans (show euler (-a) = -euler a by simp [euler])
  rw [evolution_expand,h₄,mul_zero,zero_add,← euler] at hd
  rw [h₃,neg_neg] at hd
  change a = 0
  apply two_cancel
  linear_combination -hd


theorem split (f : germs p) (hc : constraint f = 0) (he : constraint (evolution f) = 0) :
    ∃ A B : germs p, f = A + label p 1 * B ∧ Y A = 0 ∧ X (X A) = 0 ∧
      Y B = 0 ∧ X (X B) + B = 0 := by
  have hv := vanish f hc he
  rw [constraint,evolution_expand,hv,mul_zero,zero_add,sub_zero] at hc
  have h₀ := congrArg Y hc
  simp only [show Y (0 : germs p) = 0 from diff_zero e₂,show ∀ g h : germs p,
    Y (g+h) = Y g + Y h from diff_add e₂,show ∀ g h : germs p,
    Y (g*h) = Y g * h + g * Y h from diff_mul e₂,yx,Y_right,hv,mul_zero,one_mul,add_zero] at h₀
  refine ⟨f - label p 1 * Y f,Y f,by ring,?_,?_,hv,h₀⟩
  · simp [show diff e₂ (diff e₂ f) = 0 from hv]
  · simp only [show ∀ g h : germs p, X (g-h) = X g - X h from diff_sub e₁,
      show ∀ g h : germs p, X (g*h) = X g * h + g * X h from diff_mul e₁,
      X_right,zero_mul,zero_add]
    linear_combination hc - label p 1 * h₀

end Changing
end Heat.Flows
