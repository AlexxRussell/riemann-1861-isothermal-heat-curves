module

public import Heat.Helmholtz.ConicFrame

@[expose] public section

/-! Horizontal directions and the first derivative of the fibre tangent. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Complex
variable {p u v : Point} {V : Point → Point} {a b c : Scalar} {μ ν σ : ℝ} {B : Set Point}

lemma along_zero (u v : Point) (h : AnalyticAt ℝ V p) :
    alongC (ray u v) 0 (pack h) = leg u v (V p) := by
  simp only [alongC,J,ev,pack,evaluate_at,leg,ray_apply,Fin.sum_univ_three,dot₃]
  push_cast
  ring

lemma along_one (u v : Point) (h : AnalyticAt ℝ V p) :
    alongC (ray u v) 1 (pack h) = leg u v (D u V p) + I * leg u v (D v V p) := by
  simp only [alongC,first_ray,ell,ev,pack,value,evaluate_at,leg,ray_apply,D_coord _ h,
    Fin.sum_univ_three,dot₃]
  push_cast
  ring

lemma leg_zero_iff (u v x : Point) :
    leg u v x = 0 ↔ x ⬝ᵥ u = 0 ∧ x ⬝ᵥ v = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [leg] using congrArg Complex.re h,by simpa [leg] using congrArg Complex.im h⟩
  rintro ⟨h,k⟩
  simp [leg,h,k]

lemma along_horizontal (h : AnalyticAt ℝ V p)
    (hz : alongC (ray u v) 1 (pack h) = 0) :
    D u V p ⬝ᵥ u = D v V p ⬝ᵥ v ∧ D u V p ⬝ᵥ v + D v V p ⬝ᵥ u = 0 := by
  rw [along_one] at hz
  exact ⟨sub_eq_zero.mp (by simpa [leg,sub_eq_add_neg] using congrArg Complex.re hz),
    by simpa [leg] using congrArg Complex.im hz⟩

lemma tangent_at (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ) :
    tangent (input ho hx ht) =
      pack (anaTangent (Reg.eigen_analytic ho ht.first _ hx) (Reg.eigen_analytic ho ht.second _ hx)) := by
  simp only [tangent,input,Matrix.cons_val,grad_at,cross_pack]
  rfl

end Heat.Helmholtz.Conic
