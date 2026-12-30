module

public import Heat.Flows.GaussianSeries
public import Heat.Flows.Reduction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

def squareDist (x y : Point) : ℝ := ∑ i, (y i-x i)^2

def kernel (x : Point) (s : ℝ) (y : Point) := (s^3)⁻¹ * exp (-(squareDist x y * rate s))

lemma squareDist_nn (x y : Point) : 0 ≤ squareDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma squareDist_pos {x y : Point} (h : x ≠ y) : 0 < squareDist x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
    (sub_ne_zero.mpr hi.symm)⟩

lemma dist_smooth (x : Point) : ContDiff ℝ 2 (squareDist x) := by
  unfold squareDist
  fun_prop

lemma kernel_smooth (x : Point) (s : ℝ) : ContDiff ℝ 2 (kernel x s) := by
  exact contDiff_const.mul (((dist_smooth x).mul contDiff_const).neg.exp)

lemma squareDist_line (x y : Point) (i : Fin 3) :
    HasDerivAt (fun t => squareDist x (Function.update y i t)) (2*(y i-x i)) (y i) := by
  have h₁ := (((hasDerivAt_id' (y i)).sub_const (x i)).pow 2)
  have h (t : ℝ) :
      squareDist x (Function.update y i t) = (t-x i)^2 +
        (squareDist x y - (y i-x i)^2) := by
    fin_cases i <;> simp [squareDist,Fin.sum_univ_three,Function.update] <;> ring
  simp_rw [h]
  exact (h₁.add_const _).congr_deriv (by ring)

lemma kernel_line (x y : Point) (s : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => kernel x s (Function.update y i t))
      (-2*(y i-x i)*rate s*kernel x s y) (y i) := by
  have h := ((((squareDist_line x y i).mul_const (rate s)).neg).exp).const_mul ((s^3)⁻¹)
  apply h.congr_deriv
  simp only [Pi.neg_apply,Function.update_eq_self]
  unfold kernel
  ring

lemma kernel_part (x : Point) (s : ℝ) (i : Fin 3) :
    coordinate i (kernel x s) = fun y => -2*(y i-x i)*rate s*kernel x s y :=
  funext fun y => (kernel_line x y s i).deriv

lemma kernel_second (x y : Point) (s : ℝ) (i : Fin 3) :
    coordinate i (coordinate i (kernel x s)) y =
      (-2*rate s+4*(y i-x i)^2*(rate s)^2)*kernel x s y := by
  rw [kernel_part]
  have h := (((hasDerivAt_id' (y i)).sub_const (x i)).const_mul (-2)).mul_const (rate s)
  simp only [coordinate,Function.update_self]
  apply (h.fun_mul (kernel_line x y s i)).deriv.trans
  rw [Function.update_eq_self]
  ring

lemma lap_kernel (x y : Point) (s : ℝ) :
    laplacian (kernel x s) y =
      (-6*rate s+4*squareDist x y*(rate s)^2)*kernel x s y := by
  simp only [laplacian,Pi.add_apply,kernel_second,squareDist,Fin.sum_univ_three]
  ring


lemma kernel_time (x y : Point) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => kernel x r y) (s/2 * laplacian (kernel x s) y) s := by
  have h := hasDerivAt_id' s
  have ht := (h.pow 2).inv (by simpa using pow_ne_zero 2 hs.ne')
  have hc := (h.pow 3).inv (by simpa using pow_ne_zero 3 hs.ne')
  have he := ((ht.const_mul (squareDist x y)).neg).exp
  apply (hc.fun_mul he).congr_deriv
  simp only [Pi.neg_apply,Pi.inv_apply,Pi.pow_apply,lap_kernel]
  unfold kernel rate
  field_simp
  ring

lemma weight_eq (x y : Point) (s : ℝ) :
    s * kernel x s y = weight s (squareDist x y) := by
  by_cases hs : s = 0
  · subst s
    simp [weight,rate]
  unfold kernel weight rate
  field_simp

lemma squareDist_scale (x z : Point) (s : ℝ) :
    squareDist x (x+s • z) = s^2 * squareDist 0 z := by
  simp [squareDist,Fin.sum_univ_three]
  ring

def density (z : Point) := exp (-squareDist 0 z)

lemma scale (x z : Point) {s : ℝ} (hs : 0 < s) :
    kernel x s (x+s • z) = (s^3)⁻¹ * density z := by
  rw [kernel,density,squareDist_scale]
  unfold rate
  field_simp

end Thermal
end Heat.Flows
