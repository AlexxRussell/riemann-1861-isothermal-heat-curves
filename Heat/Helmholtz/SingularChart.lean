module

public import Heat.Helmholtz.UniqueCompletion
public import Heat.Helmholtz.RankOneUnique
public import Heat.Helmholtz.EnvelopeRule

@[expose] public section

/-! The singular normalized Gram plane supplies the two scalar germs
used in the rank-one equations. Its direction is (1,2π,π²). -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Singular

open Bivariate


variable {a b c : Scalar} {μ ν ρ : ℝ} {x : Point} {B : Set Point}
    {N : Labels → Point} {A F : Labels → ℝ} {p : Labels}

def tiltOf (N : Labels → Point) (z : Labels) := N z 1 / 2

structure Chart (N : Labels → Point) (A : Labels → ℝ) (p : Labels) : Prop where
  anaN : AnalyticAt ℝ N p
  anaA : AnalyticAt ℝ A p
  shape : ∀ᶠ q in 𝓝 p, N q = ![1,2*tiltOf N q,tiltOf N q^2]

lemma normalized_chart (h : NormalizedPlane a b 0 x N A)
    (hz : ∀ᶠ y in 𝓝 x, discriminant (wedge a b y) = 0) :
    Chart N A (pair a b x) := by
  refine ⟨h.direction,h.height,?_⟩
  apply h.toSubmersion.recover
  filter_upwards [h.near,hz] with y hy hy'
  have hh : discriminant (N (pair a b y)) = 0 := by
    rw [hy.direction_eq,discriminant_smul,hy',mul_zero]
  rw [discriminant,hy.slot] at hh
  apply Quadratic.three_coords
  · exact hy.slot
  · change N (pair a b y) 1 = 2*(N (pair a b y) 1 / 2)
    ring
  change N (pair a b y) 2 = (N (pair a b y) 1 / 2)^2
  linear_combination hh/4

lemma chart (h : PlaneSystem a b 0 x N A (diagonal μ ν))
    (hz : ∀ᶠ y in 𝓝 x, discriminant (wedge a b y) = 0) :
    Chart N A (pair a b x) :=
  normalized_chart h.toNormalizedPlane hz

namespace Chart

lemma tilt (h : Chart N A p) : AnalyticAt ℝ (tiltOf N) p :=
  (Pencil.analytic_component h.anaN 1).div analyticAt_const two_ne_zero

def data (h : Chart N A p) : Data p :=
  ⟨Bivariate.atPoint h.tilt,Bivariate.atPoint h.anaA⟩

lemma ruled (h : Chart N A p) (hf : AnalyticAt ℝ F p)
    (he : ∀ᶠ q in 𝓝 p, normal F q = normal F q 0 • N q) :
    Envelope.Ruled (Bivariate.atPoint h.tilt) (Bivariate.atPoint hf) := by
  constructor
  · apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [he,h.shape,hf.eventually_analyticAt] with q hq hq' hqf
    change step e₁ (step e₂ F) q = tiltOf N q * step e₁ (step e₁ F) q
    have hh := hq
    rw [normal_steps hqf,hq'] at hh
    have h₁ : 2*step e₁ (step e₂ F) q =
        step e₁ (step e₁ F) q*(2*tiltOf N q) := congrFun hh 1
    linear_combination h₁/2
  · apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [he,h.shape,hf.eventually_analyticAt] with q hq hq' hqf
    change step e₂ (step e₂ F) q = tiltOf N q * step e₁ (step e₂ F) q
    have hh := hq
    rw [normal_steps hqf,hq'] at hh
    have h₁ : 2*step e₁ (step e₂ F) q =
        step e₁ (step e₁ F) q*(2*tiltOf N q) := congrFun hh 1
    have h₂ : step e₂ (step e₂ F) q =
        step e₁ (step e₁ F) q*(tiltOf N q)^2 := congrFun hh 2
    linear_combination h₂ - tiltOf N q*h₁/2

lemma of_profile (h : Chart N A p) (hf : AnalyticAt ℝ F p)
    (he : ∀ᶠ q in 𝓝 p, PlaneEquation 0 N A (diagonal μ ν) F ρ q) :
    Solution h.data μ ν ρ (Bivariate.atPoint hf) := by
  have hh := h.ruled hf (he.mono fun _ h => h.1)
  refine ⟨hh.xy,hh.yy,?_⟩
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [he,hf.eventually_analyticAt] with q hq hqf
  change A q*step e₁ (step e₁ F) q + μ*q 0*step e₁ F q + ν*q 1*step e₂ F q = ρ*F q
  have hh := hq.2
  rw [normal_steps hqf,diagonal,linear_eval] at hh
  simp only [Matrix.cons_val] at hh
  unfold step
  unfold step at hh
  linear_combination hh

end Chart

lemma second_unit (hf : AnalyticAt ℝ F p) (hn : normal F p 0 ≠ 0) :
    IsUnit (X (X (Bivariate.atPoint hf))) := by
  apply Order.unit_of_ne
  rw [normal_steps hf] at hn
  exact hn

lemma y_ne (hp : PlaneProfile a b c μ ν ρ x 0 N A F) (hr : regular a c x) :
    Y (Bivariate.atPoint hp.analytic) ≠ 0 := by
  intro he
  have hh : fderiv ℝ F (pair a b x) e₂ = 0 := congrArg (Order.evaluate _) he
  apply hr
  rw [grad_congr hp.represents,grad_chain hp.chart.aa.differentiableAt hp.chart.ab.differentiableAt
    hp.analytic.differentiableAt,hh,zero_smul,add_zero,map_smul,cross_self,smul_zero]

end Singular

end Heat.Helmholtz.Fiber
