module

public import Heat.Helmholtz.RayLineLaw

@[expose] public section

/-! Weighted differentiation. A transverse derivative costs one order more than a derivative along the chosen line. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}


def toll (p i : Fin 3) := if i = p then 1 else 2

def rate (p : Fin 3) (T : ℝ) (i : Fin 3) := if i = p then 1 else T

def cost (p : Fin 3) : List (Fin 3) → ℕ
  | [] => 0
  | i::w => toll p i + cost p w

def scale (p : Fin 3) (T : ℝ) : List (Fin 3) → ℝ
  | [] => 1
  | i::w => rate p T i * scale p T w

lemma rate_pos (p : Fin 3) (hT : 0 ≤ T) (i : Fin 3) : 0 ≤ rate p T i := by
  unfold rate
  split <;> positivity

lemma scale_pos (p : Fin 3) (hT : 0 ≤ T) (w : List (Fin 3)) : 0 ≤ scale p T w := by
  induction w with
  | nil => exact zero_le_one
  | cons i w ih => exact mul_nonneg (rate_pos _ hT _) ih

lemma scale_le (p : Fin 3) (hT : 1 ≤ T) (w : List (Fin 3)) : scale p T w ≤ T^w.length := by
  induction w with
  | nil => simp [scale]
  | cons i w ih =>
    rw [scale,List.length_cons,pow_succ']
    exact mul_le_mul (by unfold rate;split <;> simp [hT]) ih
      (scale_pos _ (zero_le_one.trans hT) _) (zero_le_one.trans hT)

lemma perm_scale (p : Fin 3) (T : ℝ) {w v : List (Fin 3)} (h : w.Perm v) :
    scale p T w = scale p T v := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [scale,scale,ih]
  | swap i j w => simp only [scale,mul_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

lemma perm_cost (p : Fin 3) {w v : List (Fin 3)} (h : w.Perm v) :
    cost p w = cost p v := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [cost,cost,ih]
  | swap i j w => simp only [cost,add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

end Cauchy

end Heat.Helmholtz.Rational
