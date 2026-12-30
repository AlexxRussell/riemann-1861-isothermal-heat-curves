module

public import Heat.Helmholtz.UmbilicContradiction

@[expose] public section

/-! The germ condition on successive Gram derivatives follows from the ordinary rank-three test. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {a b : Scalar} {p : Point}

lemma fibre_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    fibreAxis (Null.atPoint ha) (Null.atPoint hb) = pack (anaTangent ha hb) := by
  rw [fibreAxis,grad_at,grad_at,cross_pack]
  rfl

lemma metric_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    metric (Null.atPoint ha) (Null.atPoint hb) = pack (anaGram ha hb) := by
  simp only [metric,speed,grad_at,dot_pack]
  funext i
  fin_cases i <;> rfl

lemma twist_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hw : wedge a b p ≠ 0) :
    Twisted (Null.atPoint ha) (Null.atPoint hb) := by
  intro hz
  change transport (fibreAxis _ _) (metric _ _) ⨯₃
    transport (fibreAxis _ _) (transport (fibreAxis _ _) (metric _ _)) = 0 at hz
  rw [fibre_at,metric_at,transport_pack,transport_pack,cross_pack] at hz
  apply hw
  funext i
  exact congrArg (evaluate p) (congrFun hz i)

lemma length_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hr : regular a b p) :
    let V := fibreAxis (Null.atPoint ha) (Null.atPoint hb)
    evaluate p (V ⬝ᵥ V) ≠ 0 := by
  dsimp only
  rw [fibre_at,dot_pack,evaluate_at]
  exact dot_ne hr

lemma base_independent (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hr : regular a b p) :
    let V := fibreAxis (Null.atPoint ha) (Null.atPoint hb)
    V ⬝ᵥ V ≠ 0 := by
  dsimp only
  intro he
  exact length_at ha hb hr (by rw [he,map_zero])

end Heat.Helmholtz.Umbilic
