module

public import Heat.Flows.ReducedNormalize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

lemma normal_eq (hf : AnalyticAt ℝ F p) (hn : H p 2 ≠ 0)
    (he : LineChart.transverse H V F p = 0) :
    (normalized H V).eval F p + step e₂ (step e₂ F) p = 0 := by
  rw [LineChart.transverse,normal_steps hf,dot₃,labels_decomp (V p),map_add,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul] at he
  simp only [Matrix.cons_val] at he
  simp only [Law.eval,normalized,step]
  field_simp
  simp only [step] at he
  linear_combination he

lemma evolve_eq {D : Law} (hf : AnalyticAt ℝ F p)
    (he : D.eval F p + step e₂ (step e₂ F) p = 0) :
    LineChart.reduce A W F p = (evolution A W D).eval F p := by
  rw [LineChart.reduce,normal_steps hf,dot₃,labels_decomp (W p),map_add,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul]
  simp only [Matrix.cons_val,Law.eval,evolution,step] at he ⊢
  linear_combination A p 2 * he

end Reduced
end Heat.Flows
