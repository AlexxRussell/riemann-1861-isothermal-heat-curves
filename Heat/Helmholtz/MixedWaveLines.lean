module

public import Heat.Helmholtz.MixedWavePolar

@[expose] public section

/-! Four candidate directions already suffice in the independent-speed branch. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

lemma unique_bad (hn : P ≠ 0) {a b : ℝ}
    (ha : P ⨯₃ direction a = 0) (hb : P ⨯₃ direction b = 0) : a = b := by
  have h₂ : P 2 = 0 := by simpa [direction,cross_apply] using congrFun ha 1
  have h₁ : P 0 * a = P 1 := by
    simpa [direction,cross_apply,sub_eq_zero] using congrFun ha 2
  have h₁' : P 0 * b = P 1 := by
    simpa [direction,cross_apply,sub_eq_zero] using congrFun hb 2
  have h₀ : P 0 ≠ 0 := by
    intro he
    rw [he,zero_mul] at h₁
    exact hn (funext fun i => by fin_cases i <;> simp [he,←h₁,h₂])
  exact mul_left_cancel₀ h₀ (h₁.trans h₁'.symm)

lemma four_lines (hn : P ≠ 0) (hs : ∀ i j, S i j = S j i)
    (hd : ¬ ScalarMatrix S) :
    ∃ j : Fin 11, GoodLine S j.val ∧ P ⨯₃ ray j.val ≠ 0 := by
  by_contra! h
  have hh (j : Fin 11) : GoodLine S j.val → P ⨯₃ direction j.val = 0 := by
    simpa [ray,direction] using h j
  have he (j : Fin 11) (hj : GoodLine S j.val) (k : Fin 11) (hk : j ≠ k) :
      ¬ GoodLine S k.val :=
    fun hb => hk (Fin.ext (Nat.cast_injective (unique_bad hn (hh j hj) (hh k hb))))
  have hp (a b c : Fin 11) (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
      (h₁ : ¬ GoodLine S a.val) (h₂ : ¬ GoodLine S b.val) (h₃ : ¬ GoodLine S c.val) :
      False :=
    hd (scalar_of_three hs (fun h => ha (Fin.ext (Nat.cast_injective h)))
      (fun h => hb (Fin.ext (Nat.cast_injective h))) (fun h => hc (Fin.ext (Nat.cast_injective h)))
      h₁ h₂ h₃)
  by_cases h₀ : GoodLine S (0 : Fin 11).val
  · exact hp 1 2 3 (by decide) (by decide) (by decide) (he _ h₀ _ (by decide))
      (he _ h₀ _ (by decide)) (he _ h₀ _ (by decide))
  by_cases h₁ : GoodLine S (1 : Fin 11).val
  · exact hp 0 2 3 (by decide) (by decide) (by decide) h₀
      (he _ h₁ _ (by decide)) (he _ h₁ _ (by decide))
  by_cases h₂ : GoodLine S (2 : Fin 11).val
  · exact hp 0 1 3 (by decide) (by decide) (by decide) h₀ h₁ (he _ h₂ _ (by decide))
  exact hp 0 1 2 (by decide) (by decide) (by decide) h₀ h₁ h₂

end MixedWave

end Heat.Helmholtz.Rational
