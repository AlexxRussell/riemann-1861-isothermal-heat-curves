module

public import Heat.Helmholtz.JetRead

@[expose] public section

/-! A marked null direction and its conjugate give coprime binary squares, including at parameter zero. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {p : Point} {ι : Type*}
open Complex

def axisFactor (z : ℂ) : RingC := Polynomial.X - C z
def opposite (z : ℂ) : RingC := 1 + C (star z)*Polynomial.X

lemma act_ell (z : GA p) : read p ∘ act (ell p) z =
    ![1-(read p z)^2, I*(1+(read p z)^2),2*read p z] := by
  have h : read p QuadraticAlgebra.omega = I := by apply Complex.ext <;> simp
  funext i
  fin_cases i
  · change read p (eval z (1-Polynomial.X^2)) = 1-(read p z)^2
    simp
  · change read p (eval z (C QuadraticAlgebra.omega*(1+Polynomial.X^2))) = I*(1+(read p z)^2)
    simp [h]
  change read p (eval z (2*Polynomial.X)) = 2*read p z
  simp [map_ofNat,eval_ofNat]

lemma ell_key (z : GA p) : key coord (act (ell p) z) = -(axisFactor (read p z))^2 := by
  apply Polynomial.funext
  intro a
  have h (i : Fin 3) := congrFun (act_ell z) i
  simp only [Function.comp_apply] at h
  simp only [key,Fin.sum_univ_three,h,coord,Matrix.cons_val,axisFactor,
    eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one,eval_pow,eval_neg]
  linear_combination (1 + (read p z)^2)*(1+a^2)/2 * I_sq

lemma star_key (z : GA p) :
    key coord (fun i => star (act (ell p) z i)) = (opposite (read p z))^2 := by
  apply Polynomial.funext
  intro a
  have h (i : Fin 3) := congrFun (act_ell z) i
  simp only [Function.comp_apply] at h
  simp only [key,Fin.sum_univ_three,read_star,h,coord,Matrix.cons_val,opposite,
    eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one,eval_pow,star_def,map_mul,map_sub,
    map_add,map_pow,map_one,map_ofNat,conj_I,eval_ofNat]
  linear_combination -(1 + (starRingEnd ℂ (read p z))^2)*(1+a^2)/2 * I_sq

lemma key_grow [Fintype ι] (q : ι → RingC) (v : ι → Polynomial (GA p)) (z : GA p) :
    key (extend q) (act (grow v) z) = key coord (act (ell p) z) * key q (act v z) := by
  simp only [key,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,extend,act,grow,
    eval_mul,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma key_grow_star [Fintype ι] (q : ι → RingC) (v : ι → Polynomial (GA p)) (z : GA p) :
    key (extend q) (fun i => star (act (grow v) z i)) =
      key coord (fun i => star (act (ell p) z i)) * key q (fun i => star (act v z i)) := by
  simp only [key,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,extend,act,grow,
    eval_mul,star_mul,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Heat.Helmholtz.ScalarJet
