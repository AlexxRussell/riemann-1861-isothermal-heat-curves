module

public import Heat.Helmholtz.WideWaveImaginary

@[expose] public section

/-! The derivative of the common normal scale cancels from the imaginary determinant. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Conic (coord coord_degree spot direction spot_mul Direction Isotropic alongC ray)
open Complex (I)
variable {A B V : Fin 3 → germs p} {u₀ v₀ : Point}
variable {a b c : Scalar} {B₀ : Set Point} {μ ν σ r : ℝ}
open Line (pack)
variable {w : Direction} {α β γ δ t : ℝ}

def disc (W : Point) := 4*W 0*W 2-W 1^2

lemma response_det (ha : Reads w A α β) (hb : Reads w B γ δ)
    (hs : ∀ i, Changes w t (V i)) :
    (response w (front V A B) (back V A B)).im = disc (point V)*(α*δ-γ*β) := by
  have h₁ := (ha.smul ((hs 0).add (hs 0))).add (hb.smul (hs 1))
  have h₂ := (ha.smul (hs 1)).add (hb.smul ((hs 2).add (hs 2)))
  change Reads w (front V A B) _ _ at h₁
  change Reads w (back V A B) _ _ at h₂
  rw [response,Complex.sub_im,Complex.mul_im,Complex.mul_im,h₁.1,h₂.1,h₁.2,h₂.2]
  simp only [Complex.ofReal_im,Complex.ofReal_re,map_add,disc,point,Function.comp_apply]
  ring

lemma changes (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hw : wedge a b p ≠ 0)
    (hv : Helmholtz.volume a b p = 0) (u₀ : Point) (r : ℝ) :
    ∃ t, ∀ i, Changes (ray u₀ (r • tangent a b p)) t
      (Ray.minor (Null.atPoint ha) (Null.atPoint hb) i) := by
  obtain ⟨t,ht⟩ := Helmholtz.parallel (wedge_parallel ha hb hv) hw
  refine ⟨r*t,fun i => ?_⟩
  rw [Changes,at_minor ha hb,Conic.first_ray,pack,Line.ell_at,Line.evaluate_at]
  simp only [Helmholtz.Symbol.line,Complex.add_im,Complex.ofReal_im,
    Complex.I_mul_im,Complex.ofReal_re,zero_add]
  rw [D_vec_smul,smul_eq_mul,D_coord _ (anaWedge ha hb)]
  change r * Z a b (wedge a b) p i = _
  rw [ht,Pi.smul_apply,smul_eq_mul,mul_assoc]

end WideWave

end Heat.Helmholtz.Rational
