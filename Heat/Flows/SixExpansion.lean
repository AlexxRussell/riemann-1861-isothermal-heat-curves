module

public import Heat.Flows.SixParts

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


lemma subtract_top (hr : m.regular) (hf : m.allowed f) :
    ∃ w : ℝ, let g := f - m.top p w;
      m.transverse g = 0 ∧ X (X (X g)) = 0 ∧ X (X (Y g)) = 0 ∧
      X (Y (Y g)) = 0 ∧ Y (Y (Y g)) = 0 := by
  obtain ⟨r,s,t,u,h₁,h₂,h₃,h₄,hh,hi,hj⟩ := m.thirds hr hf
  obtain ⟨w,rfl,rfl,rfl,rfl⟩ := m.common_factor hr hh hi hj
  obtain ⟨hr',hs,ht,hu⟩ := third₃ (p := p) (w*m.R) (w*m.S) (w*m.T) (w*m.U)
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · have hb := (m.top_allowed (p := p) hr w).1
    have ha := hf.1
    simp only [transverse,X,Y,diff_sub] at ha hb ⊢
    linear_combination ha - hb
  all_goals
    simp only [top,X,Y,diff_sub] at *
    first | rw [h₁,hr',sub_self] | rw [h₂,hs,sub_self] | rw [h₃,ht,sub_self] | rw [h₄,hu,sub_self]

lemma subtract_middle (hr : m.regular) (hf : m.transverse f = 0)
    (h₁ : X (X (X f)) = 0) (h₂ : X (X (Y f)) = 0)
    (h₃ : X (Y (Y f)) = 0) (h₄ : Y (Y (Y f)) = 0) :
    ∃ r s a b t : ℝ, f = affine p a b t + m.middle p r s := by
  obtain ⟨x,hx⟩ := constant (X (X f)) h₁ (by simp only [yx,h₂])
  obtain ⟨y,hy⟩ := constant (X (Y f)) h₂ (by simp only [yx,h₃])
  obtain ⟨z,hz⟩ := constant (Y (Y f)) h₃ h₄
  have hh : m.A*x+2*m.B*y+m.C*z = 0 := by
    apply faithful (p := p)
    rw [transverse,hx,hy,hz] at hf
    simp only [map_zero,map_add,map_mul,map_ofNat]
    exact hf
  have hlast : 2*m.last (x/2) (y/2) = z := by
    apply mul_left_cancel₀ hr.2.1
    linear_combination 2*m.last_identity hr (x/2) (y/2) - hh
  obtain ⟨ha,hb,hc⟩ := hessian₂ (p := p) (x/2) (y/2) (m.last (x/2) (y/2))
  rw [hlast] at hc
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ha hb
  obtain ⟨r,s,t,he⟩ := plane (f - m.middle p (x/2) (y/2))
    (by simp only [X,diff_sub,middle]; exact sub_eq_zero.mpr (hx.trans ha.symm))
    (by simp only [X,Y,diff_sub,middle]; exact sub_eq_zero.mpr (hy.trans hb.symm))
    (by simp only [Y,diff_sub,middle]; exact sub_eq_zero.mpr (hz.trans hc.symm))
  exact ⟨x/2,y/2,r,s,t,sub_eq_iff_eq_add.mp he⟩

def expansion (p : Labels) (v : Coeff 6) :=
  affine p (v 0) (v 1) (v 2) + m.middle p (v 3) (v 4) + m.top p (v 5)

theorem classification (hr : m.regular) :
    m.allowed f ↔ ∃ v : Coeff 6, m.expansion p v = f := by
  constructor
  · intro hf
    obtain ⟨w,ha,h₁,h₂,h₃,h₄⟩ := m.subtract_top hr hf
    obtain ⟨r,s,a,b,t,he⟩ := m.subtract_middle hr ha h₁ h₂ h₃ h₄
    exact ⟨![a,b,t,r,s,w],(sub_eq_iff_eq_add.mp he).symm⟩
  rintro ⟨v,rfl⟩
  exact m.sum_allowed (m.sum_allowed (m.affine_allowed _ _ _) (m.middle_allowed hr _ _))
    (m.top_allowed hr _)

end Pencil
end Six
end Heat.Flows
