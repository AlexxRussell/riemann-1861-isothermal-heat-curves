module

public import Heat.Helmholtz.ComplexKernel

@[expose] public section

/-! Comparison of the complex line integral with the real Green representation
on the diameter of the closed unit disk. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

open Reg
attribute [local instance] Measure.Subtype.measureSpace

variable {K : Set E} [CompactSpace K] {p v : Point} {t : ℝ}

omit [CompactSpace K] in
lemma source_away (h : ∀ y ∈ K, v ⬝ᵥ v < radius (embed p) y) (ht : ‖(t:ℂ)‖ ≤ 1) :
    embed (p+t • v) ∉ K := by
  intro hy
  have hn := quadratic_ne (h _ hy) ht
  rw [quadratic_real] at hn
  simp [radius] at hn

omit [CompactSpace K] in
lemma on_diameter (h : ∀ y ∈ K, v ⬝ᵥ v < radius (embed p) y)
    (ht : ‖(t:ℂ)‖ ≤ 1) (y : K) :
    Ring.inverse (complexMap K p v t) y =
      (Ring.inverse (distMap K (embed (p+t • v),0)) y : ℂ) := by
  have he := congrArg (fun a : C(K,ℂ) => a y)
    (Ring.mul_inverse_cancel _ (complexMap_unit h ht))
  change complexMap K p v t y * Ring.inverse (complexMap K p v t) y = 1 at he
  rw [complexMap_value,quadratic_real] at he
  rw [eq_inv_of_mul_eq_one_right he,kernel_map (source_away h ht)]
  simp [kernel,denom]

lemma integral_real (g : C(K,ℝ)) (h : ∀ y ∈ K, v ⬝ᵥ v < radius (embed p) y)
    (ht : ‖(t:ℂ)‖ ≤ 1) :
    complexIntegral K (complexifyMap g * Ring.inverse (complexMap K p v t)) =
      (integralKernel g (embed (p+t • v),0) : ℂ) := by
  change (∫ y : K, (g y : ℂ) * Ring.inverse (complexMap K p v t) y) =
    ((∫ y : K, g y * Ring.inverse (distMap K (embed (p+t • v),0)) y : ℝ) : ℂ)
  simp_rw [on_diameter h ht,← Complex.ofReal_mul]
  exact integral_complex_ofReal

theorem newton_on_axis {G : Field} (hG : ContDiff ℝ 2 G) (hc : HasCompactSupport G)
    [CompactSpace (tsupport (Reg.lap G))]
    (h : ∀ y ∈ tsupport (Reg.lap G), v ⬝ᵥ v < radius (embed p) y) (ht : ‖(t:ℂ)‖ ≤ 1) :
    complexNewton (restrictMap (tsupport (Reg.lap G)) (lap_continuous hG)) p v t = (G (embed (p+t • v)):ℂ) := by
  rw [complexNewton,integral_real _ h ht,recover hG hc (source_away h ht)]
  have hm : ((-8*mass:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (by norm_num) mass_pos.ne')
  rw [show -8 * (G (embed (p+t • v)) * mass) = (-8*mass)*G (embed (p+t • v)) by ring,
    Complex.ofReal_mul (-8*mass) _]
  exact inv_mul_cancel_left₀ hm _

end Heat.Helmholtz.Taylor
