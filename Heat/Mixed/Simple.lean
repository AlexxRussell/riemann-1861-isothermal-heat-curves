module

public import Heat.Mixed.Pair
public import Heat.Mixed.Obstruction

@[expose] public section

/-! Exhaustion of the case of a simple spectrum. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

lemma Weights.simple {a b c s u d : ℝ} {h : Poly} (w : Weights a b c s u d h)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    SixFamilies (factor (D a b c) h u) := by
  by_cases hc : c = 0
  · subst c; exact w.zero_last ha hb hab
  have hd := w.rows.zero_forcing ha hb hc hab hbc hac
  subst d
  have hu : u ≠ 0 := by
    intro e
    have hr := w.rel
    norm_num [e] at hr
  rw [w.distinct hab hbc hac]
  exact w.rows.sixth hu ha hb hc hab hbc hac

theorem simple_R5 {a b c : ℝ} {v : Poly} (hv : v.IsHomogeneous 6)
    (hq : L (L v) = D a b c) (h : R5 v (L v) (D a b c))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : SixFamilies v := by
  obtain ⟨α,β,he⟩ := h
  by_cases hα : α = 0
  · rw [hα,map_zero,zero_mul,zero_add] at he
    subst v
    exact pure_cube ha hb hab hbc hac hq
  obtain ⟨s,u,d,f,w,ev⟩ := mixed_shift hv hq hα he
  rw [ev]
  exact (w.simple ha hb hab hbc hac).scale _

end Heat.Normal
