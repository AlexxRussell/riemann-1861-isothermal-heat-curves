module

public import Heat.Flows.TranslationDiskWeights

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.Translation.Conformal
open Quadratic Bivariate Heat.Weighted
open scoped ContDiff
namespace Disk

variable {p x : Point} {q : Labels} {ρ : ℝ} {z : ℂ} {f g : Scalar} {j h : ℂ → ℂ}

open Spatial
variable {a b : Scalar} {k d : ℝ}

namespace Chart
variable (H : Adapted (ball p ρ) a b)
include H

lemma orthogonal (ht : Fourth (ball p ρ) a b k) (hx : x ∈ ball p ρ) :
    gradient (angleWeight k a) x ⬝ᵥ gradient (radiusLog k a b) x = 0 := by
  rw [grad_angle H k hx,grad_log H k hx,smul_dotProduct,dotProduct_sub,
    dotProduct_smul,norm H hx,mixed H hx,ht.2.2 _ hx,smul_eq_mul,smul_eq_mul,sub_self,mul_zero]

lemma magnitude (k : ℝ) (hx : x ∈ ball p ρ) :
    gradient (angleWeight k a) x ⬝ᵥ gradient (angleWeight k a) x =
      (|k| * exp (-radiusLog k a b x))^2 := by
  rw [grad_angle H k hx,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    norm H hx,mul_pow,sq_abs,radiusLog,angleWeight,Function.comp_apply,Helix.weight]
  rw [show -(k*horizontal a x+ -1*b x+0) = -k*horizontal a x + b x by ring,Real.exp_add]
  ring

/-- Constancy of the radial logarithm would make the last Gram entry
basic too, contradicting rank two. -/
lemma variable_log (k : ℝ) (hr : 0 < ρ) :
    ∃ x ∈ ball p ρ, gradient (radiusLog k a b) x ≠ 0 := by
  by_contra! h
  have hs (x) (hx : x ∈ ball p ρ) :
      Moving.Spatial.speed b x = k^2 * exp (b x)^2 := by
    have he := h x hx
    rw [grad_log H k hx,sub_eq_zero] at he
    unfold Moving.Spatial.speed
    rw [← he,smul_dotProduct,dotProduct_smul,norm H hx,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨y,hy,hn⟩ := H.different Subset.rfl H.dom (mem_ball hr)
  obtain ⟨hm,_,he⟩ := on_arc hy
  exact hn (by rw [hs _ hm,hs _ (mem_ball hr),he])

end Chart

end Disk
end TranslationODE
end Heat.Flows
