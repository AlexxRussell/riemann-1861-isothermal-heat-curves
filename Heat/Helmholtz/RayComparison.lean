module

public import Heat.Helmholtz.RayMajorant

@[expose] public section

/-! Uniform shifted majorants for first-order quasilinear expressions in the finite state. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}


lemma Major.constant (E : Space A) (p : Fin 3) (j : ℤ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    Major E p T n (2*‖(j:ℝ)‖) B (j:A) := by
  intro w _
  cases w with
  | nil => simpa only [scale,one_mul] using Realize.Bounded.constant (n:=0) E j hB [] le_rfl
  | cons i w =>
    rw [Space.word,E.constant,E.word_zero,map_zero,norm_zero]
    exact mul_nonneg (scale_pos _ hT _) (bound_pos (by positivity) hB _)

lemma polynomial (s : I → A) (E : Space A) (p : Fin 3) (hM : 0 ≤ M) (q : Poly I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (B T : ℝ), 0 ≤ B → 0 ≤ T →
      (∀ i, Major E p T N M B (s i)) → Major E p T N C B (applyAt s q) := by
  induction q using MvPolynomial.induction_on with
  | C j =>
    rw [applyAt_C]
    exact ⟨2*‖(j:ℝ)‖,by positivity,fun _ _ _ hB hT _ => Major.constant E p j hB hT⟩
  | add f g hf hg =>
    obtain ⟨C,hC,hf⟩ := hf
    obtain ⟨D,hD,hg⟩ := hg
    rw [map_add]
    exact ⟨C+D,add_nonneg hC hD,fun N B T hB hT h =>
      Major.add (hf N B T hB hT h) (hg N B T hB hT h)⟩
  | mul_X f i hf =>
    obtain ⟨C,hC,hf⟩ := hf
    rw [map_mul,applyAt_X]
    exact ⟨4*C*M,by positivity,fun N B T hB hT h =>
      Major.product (hf N B T hB hT h) (h i) hC hM hB hT⟩

lemma Major.shift (h : Major E p T n C B a) (hC : 0 ≤ C) (hB : 1 ≤ B) (hT : 0 ≤ T) :
    Shifted E p T n (3*C) B a := by
  intro w hw
  apply (h w hw).trans
  apply mul_le_mul_of_nonneg_left _ (scale_pos _ hT _)
  simp only [bound,pow_succ]
  have h₁ := Realize.weight_next w.length
  have h₂ : 0 ≤ C*B^w.length := by positivity
  calc
    _ ≤ C*B^w.length*(3*Realize.weight (w.length+1)) := mul_le_mul_of_nonneg_left h₁ h₂
    _ ≤ _ := by
      have ht := Realize.weight_pos (w.length+1)
      convert le_mul_of_one_le_right (show 0 ≤ C*B^w.length*(3*Realize.weight (w.length+1))
        by positivity) hB using 1
      ring

end Cauchy

end Heat.Helmholtz.Rational
