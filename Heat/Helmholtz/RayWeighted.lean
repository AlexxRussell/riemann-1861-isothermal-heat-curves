module

public import Heat.Helmholtz.RayCost

@[expose] public section

/-! Leibniz convolution with different majorants along the line and in the two transverse directions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}


def Growth (E : Space A) (p : Fin 3) (T : ℝ) (N : ℕ) (a : A) (U : ℕ → ℝ) :=
  ∀ w : List (Fin 3), cost p w ≤ N → ‖E.χ (E.word w a)‖ ≤ scale p T w * U w.length

variable {U V : ℕ → ℝ}

lemma Growth.le (h : Growth E p T n a U) (hm : m ≤ n) : Growth E p T m a U :=
  fun w hw => h w (hw.trans hm)

lemma Growth.lower (h : Growth E p T n a U) (i : Fin 3) (hm : toll p i + m ≤ n) :
    Growth E p T m (E.D i a) (fun k => rate p T i * U (k+1)) := by
  intro w hw
  rw [mul_left_comm]
  simpa only [cost,scale,List.length_cons,Space.word,mul_assoc] using
    h (i::w) ((Nat.add_le_add_left hw _).trans hm)

lemma scale_conv (r : ℝ) (U V : ℕ → ℝ) (n : ℕ) :
    conv n (fun i => r * U i) V = r * conv n U V ∧
    conv n U (fun i => r * V i) = r * conv n U V := by
  simp only [conv,Finset.mul_sum]
  constructor <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma Growth.mul (ha : Growth E p T n a U) (hb : Growth E p T n b V) :
    Growth E p T n (a*b) (fun k => conv k U V) := by
  intro w
  change cost p w ≤ n → ‖E.χ (E.word w (a*b))‖ ≤ scale p T w * conv w.length U V
  induction w generalizing a b U V n with
  | nil =>
    intro _
    have h₁ := ha [] (Nat.zero_le _)
    have h₂ := hb [] (Nat.zero_le _)
    simp only [Space.word,List.length_nil,scale,one_mul] at h₁ h₂
    rw [Space.word,List.length_nil,conv_zero,map_mul,norm_mul,scale,one_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  | cons i w ih =>
    intro hw
    rw [cost] at hw
    have hv := Nat.le_of_add_left_le hw
    rw [Space.word,List.length_cons,conv_succ,E.mul,E.word_add,map_add,scale]
    apply (norm_add_le _ _).trans
    apply (add_le_add (ih (ha.lower i hw) (hb.le hv) le_rfl)
      (ih (ha.le hv) (hb.lower i hw) le_rfl)).trans
    rw [(scale_conv _ _ _ _).1,(scale_conv _ _ _ _).2]
    exact le_of_eq (by ring)

end Cauchy

end Heat.Helmholtz.Rational
