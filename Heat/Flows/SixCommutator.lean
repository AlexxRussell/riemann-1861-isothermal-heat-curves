module

public import Heat.Flows.SixSymbol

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


lemma tx (f : germs p) : X (m.transverse f) = m.transverse (X f) := by
  simp only [transverse,X,Y,diff_add,diff_mul,diff_c,diff_two,comm e₂ e₁,zero_mul,mul_zero,zero_add]

lemma ty (f : germs p) : Y (m.transverse f) = m.transverse (Y f) := by
  simp only [transverse,X,Y,diff_add,diff_mul,diff_c,diff_two,comm e₂ e₁,zero_mul,mul_zero,zero_add]

lemma mx (f : germs p) : X (m.mixed f) = m.mixed (X f) := by
  simp only [mixed,X,Y,diff_add,diff_mul,diff_c,comm e₂ e₁,zero_mul,zero_add]

lemma my (f : germs p) : Y (m.mixed f) = m.mixed (Y f) := by
  simp only [mixed,X,Y,diff_add,diff_mul,diff_c,comm e₂ e₁,zero_mul,zero_add]

set_option maxHeartbeats 850000 in
/-- The commutator leaves just one new mixed third-order condition
after subtracting derivatives of the transverse equation. -/
theorem commutator (f : germs p) :
    m.transverse (m.evolution f) = m.evolution (m.transverse f) +
      8*(X (m.transverse f)+Y (m.transverse f)-m.mixed f) := by
  simp only [transverse,mixed,evolution,X,Y,diff_add,diff_mul,diff_four,diff_c,diff_two,comm e₂ e₁,zero_mul,mul_zero,add_zero,zero_add,mul_one,X_left,X_right,Y_left,Y_right]
  ring

lemma consequence (he : m.transverse f = 0) (hl : m.transverse (m.evolution f) = 0) :
    m.allowed f := by
  refine ⟨he,two_cancel (four_cancel ?_)⟩
  have h0 : m.evolution (0 : germs p) = 0 := by simp [evolution,X,Y]
  rw [m.commutator,he,h0,show X (0 : germs p) = 0 from diff_zero _,
    show Y (0 : germs p) = 0 from diff_zero _] at hl
  linear_combination -hl

lemma preserve (hf : m.allowed f) : m.transverse (m.evolution f) = 0 := by
  rw [m.commutator,hf.1,hf.2]
  simp [evolution,X,Y]

end Pencil
end Six
end Heat.Flows
