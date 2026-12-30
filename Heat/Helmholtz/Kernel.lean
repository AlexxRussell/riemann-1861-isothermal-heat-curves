module

public import Heat.Helmholtz.Laplacian
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Regularized Newton kernel in four dimensions. Its Laplacian
is a rescaled integrable function of one sign. -/

noncomputable section
namespace Heat.Helmholtz.Reg
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def radius (x y : E) := ∑ i, (y i-x i)^2
def denom (x : E) (ε : ℝ) (y : E) := ε^2 + radius x y
def kernel (x : E) (ε : ℝ) (y : E) := (denom x ε y)⁻¹
def density (z : E) := (1+radius 0 z)⁻¹ ^ 3

variable {x y : E} {ε : ℝ}

lemma radius_nonneg (x y : E) : 0 ≤ radius x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma radius_pos (h : x ≠ y) : 0 < radius x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi.symm))
  exact Finset.single_le_sum (f := fun j => (y j-x j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma denom_pos (x : E) (hε : 0 < ε) (y : E) : 0 < denom x ε y :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (radius_nonneg _ _)

lemma denom_smooth (x : E) (ε : ℝ) : ContDiff ℝ 2 (denom x ε) := by
  unfold denom radius
  fun_prop

lemma kernel_smooth (x : E) (hε : 0 < ε) : ContDiff ℝ 2 (kernel x ε) :=
  (denom_smooth x ε).inv fun y => (denom_pos x hε y).ne'

lemma denom_line (x : E) (ε : ℝ) (y : E) (i : Fin 4) :
    HasDerivAt (fun t => denom x ε (Function.update y i t)) (2*(y i-x i)) (y i) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j t => (Function.update y i t j - x j)^2)
    (A' := fun j => if i = j then 2*(y i-x i) else 0)
    (x := y i) (by
      intro j _
      by_cases he : i = j
      · subst j
        simp only [Function.update_self,ite_true]
        compute_derivative
      · simp only [Function.update_of_ne (Ne.symm he),ite_eq_right he]
        exact hasDerivAt_const _ _)
  have he := hd.const_add (ε^2)
  simpa only [denom,radius,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using he

lemma kernel_line (x : E) (hε : 0 < ε) (y : E) (i : Fin 4) :
    HasDerivAt (fun t => kernel x ε (Function.update y i t))
      (-(2*(y i-x i))*kernel x ε y^2) (y i) := by
  have h := (denom_line x ε y i).inv (by
    rw [Function.update_eq_self]
    exact (denom_pos x hε y).ne')
  refine h.congr_deriv ?_
  rw [Function.update_eq_self,kernel,inv_pow]
  ring

lemma kernel_part (x : E) (hε : 0 < ε) (i : Fin 4) :
    part i (kernel x ε) = fun y => -(2*(y i-x i))*kernel x ε y^2 :=
  funext fun y => (part_line ((kernel_smooth x hε).differentiable (by decide) y) i).unique
    (kernel_line x hε y i)

lemma kernel_second (x : E) (hε : 0 < ε) (y : E) (i : Fin 4) :
    part i (part i (kernel x ε)) y =
      8*(y i-x i)^2*kernel x ε y^3 - 2*kernel x ε y^2 := by
  have hs := (part_smooth (kernel_smooth x hε) i).differentiable (by decide) y
  apply (part_line hs i).unique
  rw [kernel_part x hε]
  simp only [Function.update_self]
  have h : HasDerivAt (fun t => -(2*(t-x i))) (-2) (y i) := by compute_derivative
  refine (h.fun_mul ((kernel_line x hε y i).pow 2)).congr_deriv ?_
  simp only [Pi.pow_apply,Function.update_eq_self]
  ring

theorem lap_kernel (x : E) (hε : 0 < ε) (y : E) :
    lap (kernel x ε) y = -8 * ε^2 * kernel x ε y^3 := by
  have he : (ε^2+radius x y) * kernel x ε y = 1 :=
    mul_inv_cancel₀ (denom_pos x hε y).ne'
  simp only [lap,kernel_second x hε y,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 8*radius x y*kernel x ε y^3 - (↑(4:ℕ):ℝ)*2*kernel x ε y^2 = _
  norm_num
  linear_combination 8*kernel x ε y^2*he

lemma density_pos (z : E) : 0 < density z :=
  pow_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (radius_nonneg 0 z))) 3

lemma density_cont : Continuous density := by
  have h : Continuous (fun z : E => 1 + radius 0 z) := by unfold radius;fun_prop
  exact (h.inv₀ (fun z => (add_pos_of_pos_of_nonneg zero_lt_one (radius_nonneg 0 z)).ne')).pow 3

lemma radius_scale (x z : E) (ε : ℝ) :
    denom x ε (x+ε • z) = ε^2 * (1+radius 0 z) := by
  simp only [denom,radius,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,
    Pi.zero_apply,sub_zero,mul_pow,← Finset.mul_sum]
  ring

theorem lap_scale (x z : E) (hε : 0 < ε) :
    lap (kernel x ε) (x+ε • z) = (ε^4)⁻¹ * (-8 * density z) := by
  rw [lap_kernel x hε,kernel,radius_scale,density,mul_inv]
  field_simp

end Heat.Helmholtz.Reg
