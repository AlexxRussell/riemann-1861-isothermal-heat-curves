module

public import Heat.Helmholtz.Jets

@[expose] public section

/-! Directional calculus, including a normalization lemma for parallel vectors. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c : Scalar} {x : Point} {A B : Point → Point}

def traceLine (a b : Scalar) (x : Point) (t : ℝ) := x + t • tangent a b x

@[simp] lemma traceLine_zero (a b : Scalar) (x : Point) : traceLine a b x 0 = x := by
  simp [traceLine]

lemma Z_line (a b : Scalar) {f : Point → E} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (traceLine a b x t)) (Z a b f x) 0 := by
  have h : HasDerivAt (traceLine a b x) (tangent a b x) 0 := by
    have hd := ((hasDerivAt_id' (0:ℝ)).smul_const (tangent a b x)).const_add x
    rw [one_smul] at hd
    exact hd
  have hf' : DifferentiableAt ℝ f (traceLine a b x 0) := by simpa
  simpa only [Function.comp_def, traceLine_zero, Z] using hf'.hasFDerivAt.comp_hasDerivAt 0 h

lemma Z_coord (a b : Scalar) (h : AnalyticAt ℝ A x) (i : Fin 3) :
    Z a b (fun y => A y i) x = Z a b A x i :=
  (Z_line a b (anaCoord h i).differentiableAt).unique
    (hasDerivAt_pi.mp (Z_line a b h.differentiableAt) i)

lemma Z_dot (a b : Scalar) (h : AnalyticAt ℝ A x) (v : Point) :
    Z a b (fun y => v ⬝ᵥ A y) x = v ⬝ᵥ Z a b A x := by
  have d := hasDerivAt_pi.mp (Z_line a b h.differentiableAt)
  apply (Z_line a b (anaDot (A := fun _ => v) analyticAt_const h).differentiableAt).unique
  simp only [dot₃]
  exact (((d 0).const_mul (v 0)).fun_add ((d 1).const_mul (v 1))).fun_add
    ((d 2).const_mul (v 2))

lemma Z_cross (a b : Scalar) (h : AnalyticAt ℝ A x) (k : AnalyticAt ℝ B x) :
    Z a b (fun y => A y ⨯₃ B y) x =
      (Z a b A x ⨯₃ B x) + (A x ⨯₃ Z a b B x) := by
  have d := hasDerivAt_pi.mp (Z_line a b h.differentiableAt)
  have e := hasDerivAt_pi.mp (Z_line a b k.differentiableAt)
  apply (Z_line a b (anaCross h k).differentiableAt).unique
  rw [hasDerivAt_pi]
  intro i
  have aux (j k : Fin 3) := ((d j).fun_mul (e k)).fun_sub ((d k).fun_mul (e j))
  fin_cases i
  · exact (aux 1 2).congr_deriv (by simp [cross_apply]; ring)
  · exact (aux 2 0).congr_deriv (by simp [cross_apply]; ring)
  · exact (aux 0 1).congr_deriv (by simp [cross_apply]; ring)

lemma Z_ratio (a b : Scalar) (h : AnalyticAt ℝ A x) {i : Fin 3} (hi : A x i ≠ 0)
    (j : Fin 3) : Z a b (fun y => A y j / A y i) x =
      (Z a b A x j * A x i - A x j * Z a b A x i) / A x i ^ 2 := by
  have d := hasDerivAt_pi.mp (Z_line a b h.differentiableAt)
  apply (Z_line a b (((anaCoord h j).div (anaCoord h i) hi)).differentiableAt).unique
  exact ((d j).fun_div (d i) (by simpa)).congr_deriv (by simp)

lemma parallel {u v : Point} (h : u ⨯₃ v = 0) (hu : u ≠ 0) :
    ∃ r : ℝ, v = r • u := by
  have nz : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp hu
  have e : (u ⬝ᵥ u) • v = (v ⬝ᵥ u) • u := by
    apply sub_eq_zero.mp
    rw [← cross_cross_eq_smul_sub_smul, h, map_zero, LinearMap.zero_apply]
  exact ⟨(u ⬝ᵥ u)⁻¹ * (v ⬝ᵥ u), by rw [mul_smul, ← e, inv_smul_smul₀ nz]⟩

lemma Z_wedge (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    Z a b (wedge a b) x = first a b x ⨯₃ third a b x := by
  have h := Z_cross a b (anaFirst ha hb) (anaSecond ha hb)
  change Z a b (wedge a b) x = (second a b x ⨯₃ second a b x) +
    (first a b x ⨯₃ third a b x) at h
  rwa [cross_self, zero_add] at h

lemma wedge_parallel (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (h : volume a b x = 0) : wedge a b x ⨯₃ Z a b (wedge a b) x = 0 := by
  unfold volume at h
  rw [Z_wedge ha hb, cross_cross_eq_smul_sub_smul', h,
    zero_smul, wedge, dot_self_cross, zero_smul, sub_zero]

end Heat.Helmholtz
