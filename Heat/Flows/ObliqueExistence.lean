module

public import Heat.Flows.ObliqueArcs

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

variable (h : Direction (ball o ρ) b R) (ha : Patch (ball o ρ) b) (hr : 0 < ρ)
include h ha hr

/-- The time-varying radial wave and the harmonic angle give a single
classical heat solution spanning at every point, on every open time interval. -/
theorem Direction.realizes :
    RadialModes.Realizes (ball o ρ) r b (Crossed.lifted r (R.angle o) (wave 1) 1) := by
  intro I hi ht
  have hc := h.chart ha hr
  have hg : Good (r '' ball o ρ) I (wave 1) := wave_good 1
  have hh : Crossed.radialHeat (r '' ball o ρ) I (wave 1) := by
    rintro t hw _ ⟨y,hy,rfl⟩
    apply wave_equation
    exact mul_one_div_cancel (ha.positive _ hy).ne'
  have he : LawOn (pair r (R.angle o) '' ball o ρ) I Crossed.metric Crossed.driftField
      (wave 1) (fun _ _ => 1) := by
    rw [← fst_image r (R.angle o)] at hg hh
    exact Crossed.law_const hg hh 1
  have hs := Transnormal.solve hc hi hg (Good.static (fun _ _ => analyticAt_const)) he
  have hf (t : ℝ) : basicOnFibres r b (ball o ρ)
      (Crossed.lifted r (R.angle o) (wave 1) 1 t) := by
    intro x hx y hy hyx
    have hu := (h.fits ha hr (Six.Pencil.Fits.full (B := ball o ρ))).upper _ hx _ hy hyx
    exact congrArg (Split.affine (wave 1) (fun _ _ => 1) t) hu
  refine ⟨⟨ha.chart,preconnected_ball _ _,hi,hs,fun t _ => arcs_iff.mp
    (fun y hy z hz e => hf t y hy z hz (fibre_includes y hy z hz e)),?_⟩,fun t _ => hf t⟩
  intro x hx
  obtain ⟨t,hu,v,hv,hn⟩ := two_times hi ht
  exact (Crossed.spans hc hx (wave_good 1) 1).mpr
    ⟨one_ne_zero,t,hu,v,hv,wave_separates zero_le_one (ha.positive _ hx).ne' hn⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
