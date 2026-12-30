module

public import Heat.Flows.SixCommutator

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}


lemma eliminate (hr : m.regular) (u v w : germs p)
    (h₁ : c p m.A*u+2*c p m.B*v+c p m.C*w = 0)
    (h₂ : (c p m.A+c p m.B)*u+(c p m.B+c p m.C)*v = 0)
    (h₃ : (c p m.A+c p m.B)*v+(c p m.B+c p m.C)*w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  let A := c p m.A
  let B := c p m.B
  let C := c p m.C
  refine ⟨cancel hr.2.2 ?_,cancel hr.2.2 ?_,cancel hr.2.2 ?_⟩ <;>
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  · linear_combination (B+C)^2 * h₁ + (C*(A+B)-2*B*(B+C)) * h₂ - C*(B+C) * h₃
  · linear_combination -(A+B)*(B+C) * h₁ + A*(B+C) * h₂ + C*(A+B) * h₃
  · linear_combination (A+B)^2 * h₁ - A*(A+B) * h₂ + (A*(B+C)-2*B*(A+B)) * h₃

/-- The two equations close at fourth order, with no division
by the individual mixed coefficients. -/
theorem fourth (hr : m.regular) (hf : m.allowed f) :
    X (X (X (X f))) = 0 ∧ X (X (X (Y f))) = 0 ∧ X (X (Y (Y f))) = 0 ∧
      X (Y (Y (Y f))) = 0 ∧ Y (Y (Y (Y f))) = 0 := by
  have h₁ : m.transverse (X (Y f)) = 0 := by rw [←tx,←ty,hf.1]; simp [X,Y]
  have h₂ : m.mixed (X f) = 0 := by rw [←mx,hf.2]; simp [X]
  have h₃ : m.mixed (Y f) = 0 := by rw [←my,hf.2]; simp [Y]
  simp only [transverse,mixed,yx] at h₁ h₂ h₃
  obtain ⟨hu,hv,hw⟩ := m.eliminate hr _ _ _ h₁ h₂ h₃
  refine ⟨cancel hr.1 ?_,hu,hv,hw,cancel hr.2.1 ?_⟩
  · have hh : m.transverse (X (X f)) = 0 := by rw [←tx,←tx,hf.1]; simp [X]
    simpa only [transverse,yx,hu,hv,mul_zero,add_zero] using hh
  have hh : m.transverse (Y (Y f)) = 0 := by rw [←ty,←ty,hf.1]; simp [Y]
  simpa only [transverse,hv,hw,mul_zero,zero_add] using hh

end Pencil
end Six
end Heat.Flows
