module

public import Heat.Flows.ReducedOperator

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Heat.Helmholtz
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

lemma step_twice (v w : Labels) (h : ContDiffAt ℝ 2 F p) :
    step v (step w F) p = Hess F p v w := by
  unfold step Hess
  rw [fderiv_clm_apply ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (differentiableAt_const w)]
  simp

lemma normal₂ (hf : ContDiffAt ℝ 2 F p) : normal F p =
    ![step e₁ (step e₁ F) p,2*step e₁ (step e₂ F) p,step e₂ (step e₂ F) p] := by
  have he : Hess F p e₁ e₂ = Hess F p e₂ e₁ := (hf.isSymmSndFDerivAt (by simp)).eq _ _
  simp only [normal,step_twice _ _ hf,he,two_mul]

lemma transverse_eq (hf : ContDiffAt ℝ 2 F p) (hn : H p 2 ≠ 0)
    (he : (normalized H V).eval F p + step e₂ (step e₂ F) p = 0) :
    LineChart.transverse H V F p = 0 := by
  rw [LineChart.transverse,normal₂ hf,dot₃,labels_decomp (V p),map_add,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul]
  simp only [Matrix.cons_val,step]
  simp only [Law.eval,normalized,step] at he
  field_simp at he
  linear_combination he

lemma evolution_eq {D : Law} (hf : ContDiffAt ℝ 2 F p)
    (he : D.eval F p + step e₂ (step e₂ F) p = 0) :
    LineChart.reduce A W F p = (evolution A W D).eval F p := by
  rw [LineChart.reduce,normal₂ hf,dot₃,labels_decomp (W p),map_add,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul]
  simp only [Matrix.cons_val,Law.eval,evolution,step] at he ⊢
  linear_combination A p 2 * he

end Flat
end Reduced
end Heat.Flows
