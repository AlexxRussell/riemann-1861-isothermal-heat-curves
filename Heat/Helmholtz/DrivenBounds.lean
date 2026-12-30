module

public import Heat.Helmholtz.DrivenSignal

@[expose] public section

/-! A common factorial bound for unknowns driven by prescribed analytic inputs. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Driven
open Null (germs)
open Line (evaluate)
open Ray (Univariate)
open Realize (Space Spec Horizontal Bounded)
variable {J I : Type} {P : J → Poly (J ⊕ I)} {l : Fin 3}
  {y : J → ℝ} {g : I → germs 0} {z : J → germs 0}

open Realize (bound bound_step bound_pos total weight tailWeight)

theorem uniform [Fintype J] [Fintype I] (P : J → Poly (J ⊕ I)) (y : J → ℝ)
    (hg : ∀ k, Univariate l (g k)) :
    ∃ M B : ℝ, 1 ≤ M ∧ 1 ≤ B ∧
      ∀ n i, Bounded (stage P l y g) n M B (base J I i) := by
  choose U V hU hV hs using signal_bound P y hg
  let E := stage P l y g
  let u : J ⊕ I → ℝ := Sum.elim (fun j => 2*‖E.χ (unknown J I j)‖) U
  let M := 1 + ∑ i, u i
  obtain ⟨hM,h₀⟩ := total u (by
    rintro (j|k)
    · change 0 ≤ 2*‖E.χ (unknown J I j)‖
      positivity
    exact hU k)
  have hd (j) := Realize.polynomial (base J I) E (M:=M) (zero_le_one.trans hM) (P j)
  choose C hC hd using hd
  let v : J ⊕ I → ℝ := Sum.elim (fun j => 3*C j) V
  let B := 1 + ∑ i, v i
  obtain ⟨hB,h₁⟩ := total v (by
    rintro (j|k)
    · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (hC j)
    exact hV k)
  have hstart (j : J) : ‖E.χ (unknown J I j)‖ ≤ bound M B 0 := by
    have hi : 2*‖E.χ (unknown J I j)‖ ≤ M := h₀ (.inl j)
    simp only [bound,pow_zero,weight,Nat.factorial_zero,Nat.cast_one,tailWeight,Nat.cast_zero]
    linarith
  have hfixed (k : I) (n) : Bounded E n M B (base J I (.inr k)) := fun w hw =>
    (hs k n w hw).trans (Cauchy.bound_mono (hU k) (hV k)
      (show U k ≤ M from h₀ (.inr k)) (show V k ≤ B from h₁ (.inr k)) _)
  refine ⟨M,B,hM,hB,?_⟩
  intro n
  induction n with
  | zero =>
    rintro (j|k)
    · intro w hw
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)]
      exact hstart j
    exact hfixed k 0
  | succ n ih =>
    rintro (j|k)
    · intro w hw
      cases w with
      | nil => exact hstart j
      | cons i w =>
        change ‖E.χ (E.word w ((stage P l y g).D i (MvPolynomial.X (.inl j))))‖ ≤ _
        rw [spatial]
        by_cases hi : i = l
        · rw [ite_eq_left hi]
          exact (hd j n B (zero_le_one.trans hB) ih w (Nat.le_of_succ_le_succ hw)).trans
            (bound_step hM (hC j) (h₁ (.inl j)) _)
        rw [ite_eq_right hi,Space.word_zero,map_zero,norm_zero]
        exact bound_pos (zero_le_one.trans hM) (zero_le_one.trans hB) _
    exact hfixed k (n+1)

end Driven

end Heat.Helmholtz.Rational
