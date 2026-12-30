module

public import Heat.Helmholtz.LineSignal

@[expose] public section

/-! The first two contracted derivatives are the complex directional jets of the weight. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Complex

variable {p : Point} {F : Scalar} {ι : Type*}

def ell (u v : Point) (f : germs p) := ev (diff u f) + I * ev (diff v f)

def square (u v : Point) (f : germs p) := ell u v (diff u f) + I * ell u v (diff v f)

lemma ell_at (u v : Point) (hf : AnalyticAt ℝ F p) :
    ell u v (atPoint hf) = Symbol.line u v F p := rfl

lemma square_at (u v : Point) (hf : AnalyticAt ℝ F p) :
    square u v (atPoint hf) = Symbol.square u v F p := by
  simp only [square,ell,ev,value,evaluate_at,Symbol.square,D_comm u v hf]
  push_cast
  linear_combination ((D v (D v F) p : ℝ) : ℂ) * I_sq

lemma ell_axis (u v : Point) (f : germs p) :
    ∑ i : Fin 3, ev (diff (axis i) f) * leg u v (axis i) = ell u v f := by
  obtain ⟨F,hF,rfl⟩ := rep f
  simp only [ell,ev,value,evaluate_at,D_grad _ hF,leg,dotProduct_comm (axis _),dot_axis]
  simp only [Fin.sum_univ_three,dot₃]
  push_cast
  ring

lemma square_axis (u v : Point) (f : germs p) :
    ∑ i : Fin 3, ell u v (diff (axis i) f) * leg u v (axis i) = square u v f := by
  rw [square]
  conv_lhs => simp only [ell,comm u (axis _),comm v (axis _),add_mul,Finset.sum_add_distrib,mul_assoc I,← Finset.mul_sum]
  rw [ell_axis,ell_axis]

lemma contract_ell (u v : Point) (A : ι → germs p) :
    contract u v (ev ∘ expand A) = ell u v ∘ A := funext fun _ => ell_axis u v _

lemma contract_square (u v : Point) (A : ι → germs p) :
    contract u v (contract u v (ev ∘ expand (expand A))) = square u v ∘ A := by
  rw [contract_ell]
  exact funext fun i => square_axis u v (A i)

lemma ev_mul (f g : germs p) : ev (f*g) = ev f * ev g := by simp [ev]

lemma ev_add (f g : germs p) : ev (f+g) = ev f + ev g := by simp [ev]

lemma ell_add (u v : Point) (f g : germs p) :
    ell u v (f+g) = ell u v f + ell u v g := by
  simp only [ell,diff_add,ev_add]
  ring

lemma ell_mul (u v : Point) (f g : germs p) :
    ell u v (f*g) = ell u v f * ev g + ev f * ell u v g := by
  simp only [ell,diff_mul,ev_add,ev_mul]
  ring

lemma square_mul (u v : Point) (f g : germs p) :
    square u v (f*g) = square u v f * ev g + 2*ell u v f * ell u v g + ev f * square u v g := by
  simp only [square,diff_mul,ell_add,ell_mul]
  unfold ell
  ring

end Heat.Helmholtz.Line
