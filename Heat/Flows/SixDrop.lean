module

public import Heat.Flows.SixFourth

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


set_option maxHeartbeats 750000 in
theorem degree_drop (hr : m.regular) (hf : m.allowed f) :
    X (X (X (m.evolution f))) = 0 ∧ X (X (Y (m.evolution f))) = 0 ∧
      X (Y (Y (m.evolution f))) = 0 ∧ Y (Y (Y (m.evolution f))) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := m.fourth hr hf
  simp only [X,Y] at h₁ h₂ h₃ h₄ h₅
  simp only [evolution,X,Y,diff_add,diff_mul,diff_four,diff_c,diff_two,comm e₂ e₁,
    X_left,X_right,Y_left,Y_right,h₁,h₂,h₃,h₄,h₅,zero_mul,mul_zero,
    add_zero,zero_add,mul_one,and_self]

theorem invariant (hr : m.regular) (hf : m.allowed f) : m.allowed (m.evolution f) := by
  obtain ⟨_,h₂,h₃,_⟩ := m.degree_drop hr hf
  exact ⟨m.preserve hf,by rw [mixed,h₂,h₃,mul_zero,mul_zero,zero_add]⟩

theorem thirds (hr : m.regular) (hf : m.allowed f) :
    ∃ R S T U : ℝ, X (X (X f)) = c p R ∧ X (X (Y f)) = c p S ∧
      X (Y (Y f)) = c p T ∧ Y (Y (Y f)) = c p U ∧
      m.A*R+2*m.B*S+m.C*T = 0 ∧ m.A*S+2*m.B*T+m.C*U = 0 ∧
      (m.A+m.B)*S+(m.B+m.C)*T = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := m.fourth hr hf
  obtain ⟨R,hR⟩ := constant (X (X (X f))) h₁ (by simp only [yx,h₂])
  obtain ⟨S,hS⟩ := constant (X (X (Y f))) h₂ (by simp only [yx,h₃])
  obtain ⟨T,hT⟩ := constant (X (Y (Y f))) h₃ (by simp only [yx,h₄])
  obtain ⟨U,hU⟩ := constant (Y (Y (Y f))) h₄ h₅
  refine ⟨R,S,T,U,hR,hS,hT,hU,?_,?_,?_⟩
  · have hh : m.transverse (X f) = 0 := by rw [←tx,hf.1]; simp [X]
    apply faithful (p := p)
    simp only [transverse,yx,hR,hS,hT] at hh
    simp only [map_zero,map_add,map_mul,map_ofNat]
    exact hh
  · have hh : m.transverse (Y f) = 0 := by rw [←ty,hf.1]; simp [Y]
    apply faithful (p := p)
    simp only [transverse,hS,hT,hU] at hh
    simp only [map_zero,map_add,map_mul,map_ofNat]
    exact hh
  have hh := hf.2
  apply faithful (p := p)
  simp only [mixed,hS,hT] at hh
  simp only [map_zero,map_add,map_mul]
  exact hh

end Pencil
end Six
end Heat.Flows
