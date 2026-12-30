module

public import Heat.Helmholtz.RayWeighted

@[expose] public section

/-! A single shifted derivative in a product costs at most the next coefficient of the same majorant. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}


abbrev Major (E : Space A) (p : Fin 3) (T : ℝ) (n : ℕ) (C B : ℝ) (a : A) :=
  Growth E p T n a (bound C B)

abbrev Shifted (E : Space A) (p : Fin 3) (T : ℝ) (n : ℕ) (C B : ℝ) (a : A) :=
  Growth E p T n a (fun k => bound C B (k+1))

lemma Major.product (ha : Major E p T n C B a) (hb : Major E p T n D B b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    Major E p T n (4*C*D) B (a*b) :=
  fun w hw => (Growth.mul ha hb w hw).trans
    (mul_le_mul_of_nonneg_left (bound_conv hC hD hB _) (scale_pos p hT _))

lemma shifted_conv (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (n : ℕ) :
    conv n (bound C B) (fun k => bound D B (k+1)) ≤ bound (4*C*D) B (n+1) := by
  apply le_trans _ (bound_conv hC hD hB (n+1))
  rw [conv_succ]
  apply le_add_of_nonneg_left
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (by positivity) (bound_pos hC hB _)) (bound_pos hD hB _)

lemma Shifted.product (ha : Major E p T n C B a) (hb : Shifted E p T n D B b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    Shifted E p T n (4*C*D) B (a*b) :=
  fun w hw => (Growth.mul ha hb w hw).trans
    (mul_le_mul_of_nonneg_left (shifted_conv hC hD hB _) (scale_pos p hT _))

lemma Major.add (ha : Major E p T n C B a) (hb : Major E p T n D B b) :
    Major E p T n (C+D) B (a+b) := by
  intro w hw
  rw [E.word_add,map_add]
  apply (norm_add_le _ _).trans
  convert add_le_add (ha w hw) (hb w hw) using 1
  unfold bound
  ring

lemma Shifted.add (ha : Shifted E p T n C B a) (hb : Shifted E p T n D B b) :
    Shifted E p T n (C+D) B (a+b) := by
  intro w hw
  rw [E.word_add,map_add]
  apply (norm_add_le _ _).trans
  convert add_le_add (ha w hw) (hb w hw) using 1
  unfold bound
  ring

end Cauchy

end Heat.Helmholtz.Rational
