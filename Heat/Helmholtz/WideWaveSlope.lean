module

public import Heat.Helmholtz.WideWaveInvertible
public import Heat.Helmholtz.EnvelopeOrdinary

@[expose] public section

/-! A rank-one Gram normal gives a proportional pair of rows, with the shearing slope as a germ. -/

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
open Fiber.Envelope (slope_ana shear)

lemma slope_eq (hp : wedge a b p 0 ≠ 0) (hd : disc (wedge a b p) = 0) :
    wedge a b p 1 = Fiber.Envelope.slope a b p * (wedge a b p 0 + wedge a b p 0) ∧
    wedge a b p 2 + wedge a b p 2 = Fiber.Envelope.slope a b p * wedge a b p 1 := by
  unfold Fiber.Envelope.slope
  rw [←two_mul,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hp)]
  refine ⟨rfl,?_⟩
  unfold disc at hd
  field_simp
  linear_combination hd

lemma singular_relation (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hp : wedge a b p 0 ≠ 0) (hd : ∀ᶠ y in 𝓝 p, disc (wedge a b y) = 0) :
    second (Null.atPoint ha) (Null.atPoint hb) =
      Null.atPoint (slope_ana ha hb hp) • first (Null.atPoint ha) (Null.atPoint hb) := by
  let W := Ray.minor (Null.atPoint ha) (Null.atPoint hb)
  let T := Null.atPoint (slope_ana ha hb hp)
  have hh : ∀ᶠ y in 𝓝 p, wedge a b y 0 ≠ 0 :=
    (anaCoord (anaWedge ha hb) 0).continuousAt.eventually_ne hp
  have he : W 1 = T * (W 0 + W 0) := by
    unfold W T
    rw [at_minor ha hb]
    exact (Null.eq_iff (anaCoord (anaWedge ha hb) 1) ((slope_ana ha hb hp).mul
      ((anaCoord (anaWedge ha hb) 0).add (anaCoord (anaWedge ha hb) 0)))).mpr
        ((hh.and hd).mono fun y hy => (slope_eq hy.1 hy.2).1)
  have hf : W 2 + W 2 = T * W 1 := by
    unfold W T
    rw [at_minor ha hb]
    exact (Null.eq_iff ((anaCoord (anaWedge ha hb) 2).add (anaCoord (anaWedge ha hb) 2))
      ((slope_ana ha hb hp).mul (anaCoord (anaWedge ha hb) 1))).mpr
        ((hh.and hd).mono fun y hy => (slope_eq hy.1 hy.2).2)
  change back W _ _ = T • front W _ _
  rw [back,front,smul_add,←mul_smul,←mul_smul,←he,←hf]

end WideWave

end Heat.Helmholtz.Rational
