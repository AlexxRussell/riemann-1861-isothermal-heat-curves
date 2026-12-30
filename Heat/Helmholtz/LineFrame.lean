module

public import Heat.Helmholtz.LineOrder
public import Heat.Helmholtz.ScaledFrame

@[expose] public section

/-! A null direction gives the real orthogonal frame used for line uniqueness. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber

variable {u v t p : Point} {f : germs p} {q μ : ℝ} {F : Scalar}

def normal (u v : Point) : Point := (1/(u ⬝ᵥ u)) • (u ⨯₃ v)

lemma frame (h : Symbol.IsNull u v) : Scaled u v (normal u v) (u ⬝ᵥ u) := by
  have hp : 0 < u ⬝ᵥ u := h.2.1.symm ▸ dot_pos h.2.2
  have ha : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u)^2 := by
    rw [cross_dot_cross,h.1,← h.2.1,zero_mul,sub_zero,sq]
  refine ⟨hp,rfl,h.2.1.symm,?_,h.1,?_,?_,?_⟩
  · rw [normal,smul_dotProduct,dotProduct_smul,ha,smul_eq_mul,smul_eq_mul]
    field_simp
  · rw [normal,dotProduct_smul,dot_self_cross,smul_zero]
  · rw [normal,dotProduct_smul,dot_cross_self,smul_zero]
  rw [normal,smul_dotProduct,ha,smul_eq_mul]
  exact mul_ne_zero (div_ne_zero one_ne_zero hp.ne') (pow_ne_zero _ hp.ne')

def lap (f : germs p) := diff (axis 0) (diff (axis 0) f) +
    diff (axis 1) (diff (axis 1) f) + diff (axis 2) (diff (axis 2) f)

def Eigen (μ : ℝ) (f : germs p) : Prop := lap f = const p μ * f

lemma lap_diff (f : germs p) (w : Point) : lap (diff w f) = diff w (lap f) := by
  simp only [lap,diff_add,comm w (axis _)]

lemma Eigen.diff (h : Eigen μ f) (w : Point) : Eigen μ (Null.diff w f) := by
  unfold Eigen at *
  rw [lap_diff,h,diff_mul,diff_const,zero_mul,zero_add]

lemma eigen_of (ha : AnalyticAt ℝ F p) (he : ∀ᶠ z in 𝓝 p, laplacian F z = μ*F z) :
    Eigen μ (atPoint ha) := by
  let A (i : Fin 3) := anaD (anaD ha (axis i)) (axis i)
  apply (eq_iff (((A 0).add (A 1)).add (A 2)) (show AnalyticAt ℝ (fun z => μ*F z) p from
    analyticAt_const.mul ha)).mpr
  filter_upwards [ha.eventually_analyticAt,he] with z hz he
  simpa only [Pi.add_apply,Null.D_axis₂ hz] using (lap_trace hz).symm.trans he

lemma resolve (h : Scaled u v t q) (w : Point) (f : germs p) :
    q * evaluate p (diff w f) = (w ⬝ᵥ u)*evaluate p (diff u f) +
      (w ⬝ᵥ v)*evaluate p (diff v f) + q*(w ⬝ᵥ t)*evaluate p (diff t f) := by
  obtain ⟨F,hF,rfl⟩ := rep f
  simp only [value,evaluate_at,D_grad _ hF]
  conv_lhs => rw [h.split w]
  simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hn := h.ne
  field_simp

lemma wave_trace (h : Scaled u v t q) (f : germs p) :
    q * evaluate p (lap f) = evaluate p (diff u (diff u f)) + evaluate p (diff v (diff v f)) +
      q * evaluate p (diff t (diff t f)) := by
  obtain ⟨F,hF,rfl⟩ := rep f
  simp only [lap,map_add,value,evaluate_at,Null.D_axis₂ hF,Symbol.gradient_second hF]
  exact h.trace (fderiv ℝ (gradient F) p).toLinearMap

end Heat.Helmholtz.Line
