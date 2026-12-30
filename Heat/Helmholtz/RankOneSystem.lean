module

public import Heat.Helmholtz.PencilUniqueness

@[expose] public section

/-! The reduced equations when the normalized Hessian direction has
rank one. A first derivative along the lines of the ruling removes
all third derivatives and the profile value. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Singular

open Bivariate


variable {p : Labels} {f g : germs p} {μ ν ρ σ : ℝ}

structure Data (p : Labels) where
  slope : germs p
  height : germs p

structure Solution (s : Data p) (μ ν ρ : ℝ) (f : germs p) : Prop where
  xy : X (Y f) = s.slope*X (X f)
  yy : Y (Y f) = s.slope*X (Y f)
  mode : s.height*X (X f) + scalar p μ * label p 0 * X f +
    scalar p ν * label p 1 * Y f = scalar p ρ * f

def Data.coeff (s : Data p) := Y s.height - s.slope*X s.height + s.height*X s.slope

variable {s : Data p}

@[simp] lemma scalar_sub (p : Labels) (a b : ℝ) :
    scalar p (a-b) = scalar p a - scalar p b := rfl

lemma analytic_cancel (hf : f ≠ 0) (h : f*g = 0) : g = 0 := by
  obtain ⟨F,hF,rfl⟩ := rep f
  obtain ⟨G,hG,rfl⟩ := rep g
  have he : ∀ᶠ y in 𝓝 p, F y*G y = 0 := Germ.coe_eq.mp (congrArg Subtype.val h)
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp
    (he.and (hF.eventually_analyticAt.and hG.eventually_analyticAt))
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ Metric.ball p r, F x ≠ 0 := by
    by_contra! hh
    exact hf ((zero_iff hF).mpr ((Metric.eventually_nhds_iff_ball.mpr ⟨r,hr,hh⟩)))
  have h₀ : G =ᶠ[𝓝 x] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx,
      (ha hx).2.1.continuousAt.eventually_ne hx'] with y hy hy'
    exact (mul_eq_zero.mp (ha hy).1).resolve_left hy'
  have hg : AnalyticOnNhd ℝ G (Metric.ball p r) := fun _ hy => (ha hy).2.2
  apply (zero_iff hG).mpr
  filter_upwards [Metric.ball_mem_nhds p hr] with y hy
  exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hx h₀ hy

namespace Solution

lemma yxx (h : Solution s μ ν ρ f) :
    Y (X (X f)) = X s.slope*X (X f) + s.slope*X (X (X f)) := by
  rw [yx,yx,h.xy]
  exact diff_mul _ _ _

lemma ruling (h : Solution s μ ν ρ f) (hu : IsUnit (X (X f))) :
    Y s.slope = s.slope*X s.slope := by
  have he := congrArg Y h.xy
  rw [yx,h.yy] at he
  have h₀ : X (s.slope*X (Y f)) = X s.slope*X (Y f)+s.slope*X (X (Y f)) := diff_mul _ _ _
  have h₁ : Y (s.slope*X (X f)) = Y s.slope*X (X f)+s.slope*Y (X (X f)) := diff_mul _ _ _
  rw [h₀,h₁,h.yxx,h.xy] at he
  have h₂ : X (s.slope*X (X f)) = X s.slope*X (X f)+s.slope*X (X (X f)) := diff_mul _ _ _
  rw [h₂] at he
  apply hu.mul_left_cancel
  linear_combination -he

lemma characteristic (h : Solution s μ ν ρ f) :
    s.coeff * X (X f) = scalar p (ρ-ν) * Y f + scalar p (μ-ρ)*s.slope * X f := by
  have hx := congrArg (diff e₁) h.mode
  have hy := congrArg (diff e₂) h.mode
  simp only [diff_add,diff_mul,diff_scalar,X_left,Y_right,X_right,Y_left,zero_mul,
    zero_add,add_zero,mul_zero,mul_one] at hx hy
  simp only [Data.coeff,scalar_sub]
  linear_combination hy - s.slope*hx - s.height*h.yxx -
    (scalar p μ*label p 0)*(yx f) - (scalar p μ*label p 0)*h.xy - scalar p ν*label p 1*h.yy

end Solution

end Singular

end Heat.Helmholtz.Fiber
