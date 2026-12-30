module

public import Heat.Helmholtz.WitnessCylinderFirst

@[expose] public section

/-! The two moving Gram entries and the nonzero curvature minor at an explicit ordinary point. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Cylinder

def F (p : Point) := 2 * (X p^3 - 4*X p + Y p^3 + Z p^3)
def G (p : Point) := 4 * (X p^4 - 4*X p^2 + Y p^4 + Z p^4)

lemma mixed (p : Point) (_ : p ∈ (univ : Set Point)) : Flows.gram A B p 1 = F p := by
  rw [Flows.gram,dA.grad,dB.grad]
  simp only [Matrix.cons_val,dot₃,F]
  linear_combination 2*X p*speed p

lemma square (p : Point) (_ : p ∈ (univ : Set Point)) : Flows.gram A B p 2 = G p := by
  rw [Flows.gram,dA.grad,dB.grad]
  simp only [Matrix.cons_val,dot₃,G]
  linear_combination 4*(X p)^2*speed p

lemma along_F : Along (tangent A B) F (fun p => S p * P p) := by
  apply (((((alongX.pow 3).sub (alongX.times 4)).add (y.pow 3)).add (z.pow 3)).times 2).change
  intro p
  norm_num [S,P,R]
  ring

lemma along_G : Along (tangent A B) G (fun p => S p * Q p) := by
  apply (((((alongX.pow 4).sub (alongX.sq.times 4)).add (y.pow 4)).add (z.pow 4)).times 4).change
  intro p
  norm_num [S,Q,A,R]
  ring

def mark : Point := ![log 2,0,log 3]

lemma mark_values : X mark = 5/2 ∧ Y mark = 1 ∧ Z mark = 3 ∧ L mark = 3/2 := by
  norm_num [X,Y,Z,L,mark,Real.exp_neg,Real.exp_log]

lemma curved : wedge A B mark ≠ 0 := by
  have ha := Reg.eigen_analytic isOpen_univ (first_mode.onSet univ)
  have hb := Reg.eigen_analytic isOpen_univ (second_mode.onSet univ)
  have hs := Slice.all (fun p => ha p (mem_univ _)) (fun p => hb p (mem_univ _))
  obtain ⟨hx,hy,hz,hl⟩ := mark_values
  refine hs.scaled (mem_univ mark) one_ne_zero mixed square along_F along_G
    first_slope second_slope ?_ ?_ ?_
  · intro p
    exact ((anaAdv (anaTangent (ha _ (mem_univ p)) (hb _ (mem_univ p))) (alongX.ana p))).congr
      (Eventually.of_forall fun q => alongX.slope q)
  · norm_num [S,K,hx,hy,hz,hl]
  norm_num [S,K,H,P,Q,R,A,hx,hy,hz,hl]

end Cylinder

end Heat.Helmholtz.Witness
