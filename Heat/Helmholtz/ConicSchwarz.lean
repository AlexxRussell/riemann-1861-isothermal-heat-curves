module

public import Heat.Helmholtz.ConicHorizontal

@[expose] public section

/-! Division by a nonzero analytic germ at the seed, and exactness of parallel gradients. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {p : Point} {m l r ρ χ B A : germs p}

def RegularGerm (m : germs p) := ∃ i, evaluate p (Line.grad m i) ≠ 0

lemma inverse_of_value {f : germs p} (h : evaluate p f ≠ 0) :
    ∃ g : germs p, g*f = 1 := by
  obtain ⟨F,hF,rfl⟩ := rep f
  rw [evaluate_at] at h
  have hg := hF.inv h
  refine ⟨Null.atPoint hg,?_⟩
  apply (eq_iff (hg.mul hF) (show AnalyticAt ℝ (fun _ : Point => (1:ℝ)) p from analyticAt_const)).mpr
  exact (hF.continuousAt.eventually_ne h).mono fun _ hx => inv_mul_cancel₀ hx

lemma slope (hm : RegularGerm m) (X : Fin 3 → germs p)
    (h : ∀ i j, X i * Line.grad m j = X j * Line.grad m i) :
    ∃ χ : germs p, X = χ • Line.grad m := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨g,hg⟩ := inverse_of_value hi
  refine ⟨g * X i,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,mul_assoc,h i j]
  linear_combination -X j * hg

lemma parallel_grad (hm : RegularGerm m) (h : Line.grad l = ρ • Line.grad m) :
    ∃ χ : germs p, Line.grad ρ = χ • Line.grad m := by
  apply slope hm
  intro i j
  have he (k) : diff (axis k) l = ρ * diff (axis k) m := congrFun h k
  have hs := comm (axis i) (axis j) l
  rw [he,he,diff_mul,diff_mul,comm (axis i) (axis j) m] at hs
  exact add_right_cancel hs

lemma parallel_pair (hm : RegularGerm m) (h : Line.grad A = r • Line.grad m - ρ • Line.grad B)
    (hg : Line.grad ρ = χ • Line.grad m) :
    ∃ k : germs p, Line.grad r = k • Line.grad m - χ • Line.grad B := by
  have he (i) : diff (axis i) A = r * diff (axis i) m - ρ * diff (axis i) B := congrFun h i
  have hu (i) : diff (axis i) ρ = χ * diff (axis i) m := congrFun hg i
  suffices ∃ k : germs p, Line.grad r + χ • Line.grad B = k • Line.grad m by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,eq_sub_of_add_eq hk⟩
  apply slope hm
  intro i j
  have hs := comm (axis i) (axis j) A
  simp only [he,diff_sub,diff_mul,hu,comm (axis i) (axis j) m,comm (axis i) (axis j) B] at hs
  simp only [Line.grad,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination hs

end Heat.Helmholtz.Conic
