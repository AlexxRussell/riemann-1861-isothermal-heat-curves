module

public import Heat.Helmholtz.RayCKHom
public import Heat.Flows.FactorialBounds

@[expose] public section

/-! Every analytic germ admits a uniform factorial majorant on the chosen coordinate line. -/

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


lemma tail (n : ℕ) : ((n:ℝ)+1)*(n+2) ≤ 2*3^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith

lemma absorb (hC : 0 ≤ C) (hB : 0 ≤ B) (n : ℕ) :
    C * B^n * n.factorial ≤ bound (2*C) (3*B) n := by
  have ht := tail n
  rw [bound,Realize.weight,Realize.tailWeight,mul_pow]
  field_simp
  convert mul_le_mul_of_nonneg_left ht
    (show 0 ≤ C*B^n by positivity) using 1 <;> ring

lemma line_estimate (o : Point) (f : germs o) (p : Fin 3) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ n,
      ‖Line.evaluate o ((Realize.ringAt o).word (List.replicate n p) f)‖ ≤ bound C B n := by
  obtain ⟨F,hF,he⟩ := Null.rep f
  rw [←he]
  obtain ⟨C,B,hC,hB,ht⟩ := Thermal.analytic_bounds hF
  refine ⟨2*C,3*(B*‖axis p‖),by positivity,by positivity,fun n => ?_⟩
  have hi := ht.self_of_nhds n
  have hj := steps_axis hF (fun _ : Fin n => p)
  rw [List.ofFn_const] at hj
  rw [germ_word,Line.evaluate_at,hj]
  apply ((iteratedFDeriv ℝ n F o).le_opNorm _).trans
  have hv := mul_le_mul_of_nonneg_right hi (show 0 ≤ ‖axis p‖^n by positivity)
  simp only [Function.comp_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply hv.trans
  convert absorb hC.le (show 0 ≤ B*‖axis p‖ by positivity) n using 1
  rw [mul_pow]
  ring

end Cauchy

end Heat.Helmholtz.Rational
