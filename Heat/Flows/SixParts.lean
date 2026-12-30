module

public import Heat.Flows.SixCoefficients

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


def top (p : Labels) (w : ℝ) := part₃ p (w*m.R) (w*m.S) (w*m.T) (w*m.U)

def middle (p : Labels) (r s : ℝ) := part₂ p r s (m.last r s)

lemma top_allowed (hr : m.regular) (w : ℝ) : m.allowed (m.top p w) := by
  unfold allowed top transverse mixed
  obtain ⟨h₁,h₂,h₃⟩ := hessian₃ (p := p) (w*m.R) (w*m.S) (w*m.T) (w*m.U)
  obtain ⟨_,h₄,h₅,_⟩ := third₃ (p := p) (w*m.R) (w*m.S) (w*m.T) (w*m.U)
  have h₆ := congrArg (c p) (m.left_identity hr)
  have h₇ := congrArg (c p) (show m.A*m.S+2*m.B*m.T+m.C*m.U = 0 from m.last_identity hr _ _)
  have h₈ := congrArg (c p) m.middle_identity
  constructor
  · rw [h₁,h₂,h₃]
    simp only [map_mul,map_add,map_ofNat,map_zero] at h₆ h₇ ⊢
    linear_combination 6*c p w*label p 0*h₆ + 6*c p w*label p 1*h₇
  rw [h₄,h₅]
  simp only [map_mul,map_add,map_ofNat,map_zero] at h₈ ⊢
  linear_combination 6*c p w*h₈

lemma middle_allowed (hr : m.regular) (r s : ℝ) : m.allowed (m.middle p r s) := by
  obtain ⟨hx,hm,hy⟩ := hessian₂ (p := p) r s (m.last r s)
  unfold allowed middle transverse mixed
  rw [hx,hm,hy]
  constructor
  · have hh := congrArg (c p) (m.last_identity hr r s)
    simp only [map_mul,map_add,map_ofNat,map_zero] at hh ⊢
    linear_combination 2*hh
  simp [X]

lemma sum_allowed {g : germs p} (hf : m.allowed f) (hg : m.allowed g) : m.allowed (f+g) := by
  unfold allowed transverse mixed at *
  simp only [X,Y,diff_add]
  constructor
  · linear_combination hf.1 + hg.1
  linear_combination hf.2 + hg.2

def affine (p : Labels) (r s t : ℝ) := c p r*label p 0+c p s*label p 1+c p t

lemma affine_allowed (r s t : ℝ) : m.allowed (affine p r s t) := by
  simp [allowed,affine,transverse,mixed,X,Y]

end Pencil
end Six
end Heat.Flows
