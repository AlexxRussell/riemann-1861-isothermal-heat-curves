module

public import Heat.Helmholtz.RayCK

@[expose] public section

/-! Directional majorants imply a converging three-variable Taylor series for every state coordinate. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}

open Realize (series Bounded series_bound Spec centered steps_axis Word series_derivative
  Horizontal Generates germ_word)
open Null (germs)
open scoped NNReal ENNReal
variable {o : Point}


lemma standard (h : ∀ n, Major E p T n M B a) (hM : 1 ≤ M) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (k : ℕ) : Bounded E k M (B*T) a := by
  intro w _
  apply (h (cost p w) w le_rfl).trans
  have hm := bound_pos (zero_le_one.trans hM) (zero_le_one.trans hB) w.length
  apply (mul_le_mul_of_nonneg_right (scale_le p hT w) hm).trans
  rw [bound,bound,mul_pow]
  exact le_of_eq (by ring)

theorem radius (h : ∀ n, Bounded E n M B a) (hM : 1 ≤ M) (hB : 1 ≤ B) :
    0 < (series E a).radius := by
  have hB' : 0 < 3*B := by linarith
  let r : ℝ≥0 := ⟨(3*B)⁻¹,(inv_pos.mpr hB').le⟩
  have hr : 0 < r := inv_pos.mpr hB'
  apply (ENNReal.coe_pos.mpr hr).trans_le
  apply (series E a).le_radius_of_bound M
  intro n
  have h₁ := series_bound (zero_le_one.trans hM) (zero_le_one.trans hB) (h n)
  apply (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (r:ℝ)^n by positivity)).trans
  change M * (3 * B)^n * ((3 * B)⁻¹)^n ≤ M
  rw [mul_assoc,←mul_pow,mul_inv_cancel₀ hB'.ne',one_pow,mul_one]

lemma represent (hr : 0 < (series E a).radius) (o : Point) :
    ∃ f : germs o, Spec E a f := by
  refine ⟨Null.atPoint (centered hr o).analyticAt,?_⟩
  intro w
  rw [germ_word,Line.evaluate_at]
  let t : Realize.Word w.length := w.get
  have he : List.ofFn t = w := List.ofFn_get w
  have hh := (steps_axis (centered hr o).analyticAt t).trans (series_derivative hr o t)
  rw [he] at hh
  exact hh

end Cauchy

end Heat.Helmholtz.Rational
