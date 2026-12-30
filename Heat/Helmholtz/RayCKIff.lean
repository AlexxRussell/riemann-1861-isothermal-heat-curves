module

public import Heat.Helmholtz.RayAlong

@[expose] public section

/-! Existence and uniqueness of the analytic realization are equivalent to factorial control in the one indicated direction. -/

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


def Admissible (E : Space A) (p : Fin 3) (s : I → A) :=
  ∃ M B, 1 ≤ M ∧ 1 ≤ B ∧ Along E p s M B

lemma bound_mono (hC : 0 ≤ C) (hB : 0 ≤ B) (he : C ≤ D) (hf : B ≤ T) (n : ℕ) :
    bound C B n ≤ bound D T n := by
  unfold bound
  exact mul_le_mul_of_nonneg_right (mul_le_mul he (pow_le_pow_left₀ hB hf n)
    (pow_nonneg hB _) (hC.trans he)) (Realize.weight_pos n).le

lemma line_condition [Fintype I] (s : I → A) (p : Fin 3) {φ : A →+* germs o} (h : Horizontal E o φ) :
    Admissible E p s := by
  choose C B hC hB he using fun i => line_estimate o (φ (s i)) p
  obtain ⟨hM,hm⟩ := Realize.total C hC
  obtain ⟨hT,ht⟩ := Realize.total B hB
  refine ⟨_,_,hM,hT,fun i n => ?_⟩
  rw [←h.spec (s i)]
  exact (he i n).trans (bound_mono (hC i) (hB i) (hm i) (ht i) n)

theorem Law.criterion [Fintype I] (h : Law E p s) (hg : Generates (axial E p s))
    (o : Point) : Admissible E p s ↔ ∃! φ : A →+* germs o, Horizontal E o φ := by
  constructor
  · rintro ⟨M,B,hM,hB,ha⟩
    exact h.realize hg hM hB ha o
  rintro ⟨φ,hφ,_⟩
  exact line_condition s p hφ

end Cauchy

end Heat.Helmholtz.Rational
