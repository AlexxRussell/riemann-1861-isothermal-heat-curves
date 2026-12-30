module

public import Heat.Flows.SixExpansion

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


lemma c_zero {z : ℝ} (hz : c p z = 0) : z = 0 :=
  faithful (p := p) (hz.trans (map_zero _).symm)

lemma affine_flat (a b t : ℝ) :
    X (X (affine p a b t)) = 0 ∧ X (Y (affine p a b t)) = 0 ∧
    Y (Y (affine p a b t)) = 0 := by simp [affine,X,Y]

lemma top_zero (hr : m.regular) {v : Coeff 6} (h : m.expansion p v = 0) :
    v 5 = 0 := by
  obtain ⟨_,hb,hc⟩ := affine_flat (p := p) (v 0) (v 1) (v 2)
  obtain ⟨_,h₂,h₃⟩ := hessian₂ (p := p) (v 3) (v 4) (m.last (v 3) (v 4))
  obtain ⟨_,h₄,h₅,_⟩ := third₃ (p := p) (v 5*m.R) (v 5*m.S) (v 5*m.T) (v 5*m.U)
  simp only [X,Y] at hb hc h₂ h₃ h₄ h₅
  rcases m.mixed_ne hr with hs|ht
  · have he := congrArg (fun g => X (X (Y g))) h
    simp only [expansion,middle,top,X,Y,diff_add] at he
    rw [hb,h₂,diff_zero,diff_c,h₄,diff_zero,diff_zero,diff_zero,zero_add,zero_add] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (c_zero he)).resolve_left (by norm_num))).resolve_right hs
  have he := congrArg (fun g => X (Y (Y g))) h
  simp only [expansion,middle,top,X,Y,diff_add] at he
  rw [hc,h₃,diff_zero,diff_c,h₅,diff_zero,diff_zero,diff_zero,zero_add,zero_add] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (c_zero he)).resolve_left (by norm_num))).resolve_right ht

theorem unique (hr : m.regular) {v : Coeff 6} (h : m.expansion p v = 0) : v = 0 := by
  have hw := m.top_zero hr h
  have ht : m.top p (v 5) = 0 := by simp [hw,top,part₃,cubic]
  rw [expansion,ht,add_zero] at h
  obtain ⟨ha,hb,_⟩ := affine_flat (p := p) (v 0) (v 1) (v 2)
  obtain ⟨h₁,h₂,_⟩ := hessian₂ (p := p) (v 3) (v 4) (m.last (v 3) (v 4))
  have he := congrArg (fun g => X (X g)) h
  have hf := congrArg (fun g => X (Y g)) h
  simp only [middle,X,Y,diff_add,diff_zero] at he hf
  simp only [X,Y] at ha hb h₁ h₂
  rw [ha,h₁,zero_add] at he
  rw [hb,h₂,zero_add] at hf
  have hr' : v 3 = 0 := by linarith [c_zero he]
  have hs : v 4 = 0 := by linarith [c_zero hf]
  have hm : m.middle p (v 3) (v 4) = 0 := by simp [hr',hs,middle,part₂,quadratic,last]
  rw [hm,add_zero] at h
  have hx := congrArg X h
  have hy := congrArg Y h
  simp [X,Y,affine] at hx hy
  have hc : v 2 = 0 := by simpa [affine,hx,hy] using h
  funext i
  fin_cases i <;> simp [hw,hr',hs,hx,hy,hc]

end Pencil
end Six
end Heat.Flows
