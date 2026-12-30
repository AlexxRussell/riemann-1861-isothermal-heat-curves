module

public import Heat.Helmholtz.JetDisk

@[expose] public section

/-! A symmetric quadratic vanishing on the null cone is a scalar multiple of the Euclidean metric. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {p : Point} {U : (Fin 3 × Fin 3) → germs p}

def quadraticForm (U : (Fin 3 × Fin 3) → germs p) (v : Direction) :=
  ∑ i, ∑ j, ev (U (i,j)) * (v j * v i)

lemma quadratic_null (h : restrictSymbol (extend coord) U = 0) (z : ℂ) :
    quadraticForm U (direction (some z)) = 0 := by
  have he := congrArg (fun P : RingC => (evalRingHom z) P) h
  simpa only [restrictSymbol,map_sum,Fintype.sum_prod_type,map_zero,coe_evalRingHom,
    eval_mul,eval_C,extend,quadraticForm,direction,Function.comp_apply,finite_spot] using he

lemma quadratic_scalar (h : restrictSymbol (extend coord) U = 0)
    (hs : ∀ i j, U (i,j) = U (j,i)) (i j : Fin 3) :
    evaluate p (U (i,j)) = if i = j then evaluate p (U (0,0)) else 0 := by
  have h₀ := quadratic_null h 0
  have h₁ := quadratic_null h 1
  have h₂ := quadratic_null h Complex.I
  rw [direction_some] at h₀ h₁ h₂
  simp only [quadraticForm,Fin.sum_univ_three,Matrix.cons_val,hs 1 0,hs 2 1,hs 2 0,
    Complex.I_sq] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  have a := congrArg Complex.re h₀
  have b := congrArg Complex.im h₀
  have c := congrArg Complex.re h₁
  have d := congrArg Complex.im h₁
  have e := congrArg Complex.im h₂
  simp [ev] at a b c d e
  fin_cases i <;> fin_cases j <;> norm_num [hs 1 0,hs 2 1,hs 2 0] <;> linarith

end Heat.Helmholtz.ScalarJet
