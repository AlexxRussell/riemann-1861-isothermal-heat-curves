module

public import Heat.Helmholtz.JetNullTensor

@[expose] public section

/-! The weight is constant along scalar levels. Its spatial derivative is therefore parallel to the label. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec)
variable {p : Point} {s : Spec} {A B : Field s p} {n : ℕ} {ι : Type*}


def rate (A : Field s p) := const p s.η * weight A ^ 2 + A.qinv * A.F 3

lemma weight_derivative (A : Field s p) (v : Point) :
    diff v (weight A) = rate A * diff v A.r := by
  have h := congrArg (diff v) A.invert
  have h₀ : diff v (1 : germs p) = 0 := by simpa only [map_one] using diff_const (p := p) v 1
  rw [h₀,diff_mul,pressure,diff_sub,diff_const,diff_mul,diff_const,A.chain] at h
  rw [weight,diff_mul,A.chain,rate,weight]
  have he := A.invert
  unfold pressure at he
  change diff v A.qinv * A.F 2 + A.qinv * (A.F 3 * diff v A.r) = _
  linear_combination A.qinv * A.F 2 * h - diff v A.qinv * A.F 2 * he

def radial (A : Field s p) := rate A + const p s.η * weight A ^ 2

lemma quad_formula (A : Field s p) (i j : Fin 3) :
    A.quad (i,j) = 4*weight A*diff (axis j) (diff (axis i) A.r) +
      4*radial A * Line.grad A.r i * Line.grad A.r j := by
  simp only [Field.quad,quad,advance,expand,coupling,Line.grad,diff_mul,diff_add,
    weight_derivative,radial]
  ring

lemma quad_symm (A : Field s p) (i j : Fin 3) : A.quad (i,j) = A.quad (j,i) := by
  rw [quad_formula,quad_formula,comm]
  ring

lemma contract_grad (A : Field s p) (i : Fin 3) :
    (∑ j, A.quad (i,j) * Line.grad A.r j) =
      2*weight A * Line.grad (kinetic A.r) i +
      4*radial A * Line.grad A.r i * kinetic A.r := by
  simp only [quad_formula,kinetic,Line.grad,diff_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [sq,diff_mul,comm (axis i) (axis j)]
  ring

lemma parallel_speed (h : P s.η (coupling A A) = 0) :
    ∃ t : ℝ, ∀ i, evaluate p (Line.grad (kinetic A.r) i) = t * evaluate p (Line.grad A.r i) := by
  have he := quadratic_scalar (U := A.quad) h (quad_symm A)
  let L := evaluate p
  refine ⟨(L (A.quad (0,0)) - L (4*radial A*kinetic A.r))/L (2*weight A),?_⟩
  intro i
  have ht := congrArg L (contract_grad A i)
  have hm : ∀ i j, L (A.quad (i,j)) = if i = j then L (A.quad (0,0)) else 0 := he
  rw [map_sum] at ht
  have hs (j : Fin 3) (_ : j ∈ Finset.univ) (hji : j ≠ i) :
      L (A.quad (i,j) * Line.grad A.r j) = 0 := by
    rw [map_mul,hm i j,ite_eq_right (Ne.symm hji),zero_mul]
  rw [Finset.sum_eq_single i hs (by simp),map_mul,hm i i,ite_eq_left rfl] at ht
  simp only [map_add,map_mul] at ht
  have hn : L (2*weight A) ≠ 0 := by simp [L,map_ofNat,weight_ne]
  rw [div_mul_eq_mul_div,eq_div_iff hn,map_mul,map_mul,map_mul]
  dsimp only [L] at ht ⊢
  linear_combination -ht

end Heat.Helmholtz.ScalarJet
