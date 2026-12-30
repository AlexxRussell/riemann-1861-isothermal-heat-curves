module

public import Heat.Helmholtz.UmbilicDerivative

@[expose] public section

/-! If the mixed Gram entry were basic the Gram data would lie in an affine line on each fibre. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


namespace Ruling

variable {p : Point} (s : Ruling p)


lemma metric_formula : metric s.A s.B =
    ![s.r*s.r*s.C - 2*s.r*s.ρ*s.d + s.ρ*s.ρ*speed s.B,s.r*s.d - s.ρ*speed s.B,speed s.B] := by
  simp only [metric,speed,C,d,N,s.label,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm (Line.grad s.B) (Line.grad s.m)]
  congr 1
  ring

def normal : Vec p := ![s.ρ*s.ρ,-s.ρ,1]

lemma normal_stationary : transport s.V s.normal = 0 := by
  funext i
  fin_cases i
  · change walk s.V (s.ρ*s.ρ) = 0
    rw [walk_mul,s.walkρ,mul_zero,zero_mul,add_zero]
  · change walk s.V (-s.ρ) = 0
    simpa only [walk_zero,s.walkρ,zero_sub,neg_zero] using walk_sub s.V 0 s.ρ
  exact walk_const _ 1

lemma metric_line (h : walk s.V s.d = 0) :
    transport s.V (metric s.A s.B) = walk s.V (speed s.B) • s.normal := by
  have h₂ : walk s.V 2 = 0 := by
    rw [← one_add_one_eq_two,walk_add,show walk s.V 1 = 0 from walk_const _ 1,zero_add]
  rw [s.metric_formula]
  funext i
  fin_cases i <;> simp [transport,normal] <;>
    simp only [walk_mul,walk_add,walk_sub,h₂,s.walkr,s.walkρ,s.walkC,h] <;> ring

lemma walkd : walk s.V s.d ≠ 0 := by
  intro h
  apply s.twisted
  rw [s.metric_line h,transport_smul,s.normal_stationary,smul_zero,add_zero,map_smul,
    map_smul,LinearMap.smul_apply,cross_self,smul_zero,smul_zero]

end Ruling

end Heat.Helmholtz.Umbilic
