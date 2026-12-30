module

public import Heat.Flows.Profile
public import Heat.Flows.HeatPoly
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Real quadratic polynomials with the linear term written as twice
the scalar product. This keeps the tangent equations polynomial. -/

namespace Quadratic

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

structure Form where
  A : Mat
  l : Point
  c : ℝ
  symm : A.IsSymm

namespace Vec

variable {f g : ℝ → Point} {x y u v : Point} {t : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {F G : E → Point}

lemma dot (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun r => f r ⬝ᵥ g r) (u ⬝ᵥ g t + f t ⬝ᵥ v) t := by
  rw [hasDerivAt_pi] at hf hg
  simp only [dot₃]
  exact ((((hf 0).fun_mul (hg 0)).fun_add ((hf 1).fun_mul (hg 1))).fun_add
    ((hf 2).fun_mul (hg 2))).congr_deriv (by ring)

lemma cross (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun r => f r ⨯₃ g r) ((u ⨯₃ g t) + (f t ⨯₃ v)) t := by
  rw [hasDerivAt_pi] at hf hg ⊢
  intro i
  have aux (j k : Fin 3) := (((hf j).fun_mul (hg k)).fun_sub ((hf k).fun_mul (hg j)))
  fin_cases i
  · exact (aux 1 2).congr_deriv (by simp [cross_apply]; ring)
  · exact (aux 2 0).congr_deriv (by simp [cross_apply]; ring)
  · exact (aux 0 1).congr_deriv (by simp [cross_apply]; ring)

lemma mul (A : Mat) (hf : HasDerivAt f u t) :
    HasDerivAt (fun r => A *ᵥ f r) (A *ᵥ u) t := by
  rw [hasDerivAt_pi]
  intro i
  have h := dot (hasDerivAt_const t (A i)) hf
  rw [zero_dotProduct,zero_add] at h
  exact h

lemma triple {f g h : ℝ → ℝ} {r s d : ℝ}
    (hf : HasDerivAt f r t) (hg : HasDerivAt g s t) (hh : HasDerivAt h d t) :
    HasDerivAt (fun w => (![f w,g w,h w] : Point)) ![r,s,d] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

lemma smooth_dot (hf : ContDiff ℝ n F) (hg : ContDiff ℝ n G) :
    ContDiff ℝ n (fun r => F r ⬝ᵥ G r) := by
  rw [contDiff_pi] at hf hg
  simp only [dot₃]
  exact (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))

lemma smooth_cross (hf : ContDiff ℝ n F) (hg : ContDiff ℝ n G) :
    ContDiff ℝ n (fun r => F r ⨯₃ G r) := by
  rw [contDiff_pi] at hf hg ⊢
  intro i
  have aux (j k : Fin 3) := ((hf j).mul (hg k)).sub ((hf k).mul (hg j))
  fin_cases i
  · exact aux 1 2
  · exact aux 2 0
  · exact aux 0 1

lemma smooth_mul (A : Mat) (hf : ContDiff ℝ n F) :
    ContDiff ℝ n (fun r => A *ᵥ F r) := by
  apply contDiff_pi.mpr
  intro i
  exact smooth_dot (contDiff_const (c := A i)) hf

lemma smooth_triple {f g h : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hh : ContDiff ℝ n h) : ContDiff ℝ n (fun w => (![f w,g w,h w] : Point)) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

end Vec


namespace Form

def value (f : Form) (x : Point) : ℝ := x ⬝ᵥ f.A *ᵥ x + 2 * (f.l ⬝ᵥ x) + f.c
def U (f : Form) (x : Point) : Point := f.A *ᵥ x + f.l

variable (f : Form) {n : WithTop ℕ∞}

lemma smooth : ContDiff ℝ n f.value :=
  ((Vec.smooth_dot contDiff_id (Vec.smooth_mul f.A contDiff_id)).add
    (contDiff_const.mul (Vec.smooth_dot contDiff_const contDiff_id))).add contDiff_const

lemma smoothU : ContDiff ℝ n f.U :=
  (Vec.smooth_mul f.A contDiff_id).add contDiff_const

lemma du {r : ℝ → Point} {v : Point} {t : ℝ} (h : HasDerivAt r v t) :
    HasDerivAt (fun s => f.U (r s)) (f.A *ᵥ v) t := (Vec.mul _ h).add_const _

lemma dvalue {r : ℝ → Point} {v : Point} {t : ℝ} (h : HasDerivAt r v t) :
    HasDerivAt (fun s => f.value (r s)) (2 * (f.U (r t) ⬝ᵥ v)) t := by
  have hf := Vec.dot h (Vec.mul f.A h)
  have hg := (Vec.dot (hasDerivAt_const t f.l) h).const_mul 2
  apply ((hf.fun_add hg).add_const f.c).congr_deriv
  simp only [U,add_dotProduct,zero_dotProduct,zero_add]
  rw [f.symm.dotProduct_mulVec_comm (x := r t), dotProduct_comm v]
  ring

lemma grad (x : Point) : gradient f.value x = (2:ℝ) • f.U x := by
  funext i
  apply coordinate_of_deriv
  apply (f.dvalue (hasDerivAt_update x i (x i))).congr_deriv
  simp

end Form
end Quadratic
end Heat.Flows
