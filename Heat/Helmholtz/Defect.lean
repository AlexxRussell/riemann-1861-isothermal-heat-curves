module

public import Heat.Helmholtz.Curvature

@[expose] public section

/-! The two symmetric trace-free constraints determine the defect up to a
single scalar. Its linear part is reflection in the horizontal plane. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {L : Point →ₗ[ℝ] Point} {U V X w T : Point} {r : ℝ}

def slope (L : Point →ₗ[ℝ] Point) (U : Point) := (L U ⬝ᵥ U) / (U ⬝ᵥ U)

lemma Constrained.own (h : Constrained L U) (hn : U ≠ 0) :
    L U = slope L U • U := by
  have he : L U ⨯₃ U = 0 := by
    apply dotProduct_eq
    intro v
    rw [h.1 U v, dotProduct_comm, dot_cross_self,zero_dotProduct]
  obtain ⟨r,hr⟩ := parallel (v := L U) (by rw [← cross_anticomm,he,neg_zero]) hn
  have hh : U ⬝ᵥ U ≠ 0 := mt dotProduct_self_eq_zero.mp hn
  rw [slope,hr,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀ _ hh]

lemma horizontal_laws (hu : Constrained L U) (hv : Constrained L V) (ht : U ⨯₃ V ≠ 0) :
    L U = slope L U • U ∧ L V = slope L U • V ∧
    (L (U ⨯₃ V)) ⬝ᵥ (U ⨯₃ V) = -(slope L U * ((U ⨯₃ V) ⬝ᵥ (U ⨯₃ V))) := by
  have h₁ := hu.own (by intro h; apply ht; simp [h])
  have h₂ := hv.own (by intro h; apply ht; simp [h])
  have h₃ := hu.1 V (U ⨯₃ V)
  have h₄ := hv.1 U (U ⨯₃ V)
  rw [h₁,map_smul,LinearMap.smul_apply,smul_dotProduct,smul_eq_mul,
    cross_dot _ V U,← cross_anticomm U V,dotProduct_neg] at h₄
  rw [h₂,map_smul,LinearMap.smul_apply,smul_dotProduct,smul_eq_mul,
    ← cross_anticomm U V, neg_dotProduct,mul_neg,cross_dot _ U V] at h₃
  have hn : (U ⨯₃ V) ⬝ᵥ (U ⨯₃ V) ≠ 0 := mt dotProduct_self_eq_zero.mp ht
  have he : slope L V = slope L U := mul_right_cancel₀ hn (by linarith)
  exact ⟨h₁,he ▸ h₂,by linarith⟩

lemma vertical_part (hu : L U = r • U) (hv : L V = r • V) (ht : U ⨯₃ V ≠ 0) :
    ∃ w, ∀ X : Point, L X = r • X + ((U ⨯₃ V) ⬝ᵥ X) • w := by
  let T := U ⨯₃ V
  let R : Point →ₗ[ℝ] Point := L - r • LinearMap.id
  have h₁ : R U = 0 := by simp [R,hu]
  have h₂ : R V = 0 := by simp [R,hv]
  have hn : T ⬝ᵥ T ≠ 0 := mt dotProduct_self_eq_zero.mp ht
  refine ⟨(T ⬝ᵥ T)⁻¹ • R T,fun X => ?_⟩
  have he : R (T ⨯₃ (T ⨯₃ X)) = 0 := by
    rw [cross_cross_eq_smul_sub_smul U V (T ⨯₃ X),map_sub,map_smul,map_smul,h₁,h₂,
      smul_zero,smul_zero,sub_zero]
  rw [cross_cross_eq_smul_sub_smul',map_sub,map_smul,map_smul,sub_eq_zero] at he
  have hh : (T ⬝ᵥ X) • ((T ⬝ᵥ T)⁻¹ • R T) = R X := by
    rw [smul_comm,he,inv_smul_smul₀ hn]
  change L X = r • X + (T ⬝ᵥ X) • ((T ⬝ᵥ T)⁻¹ • R T)
  rw [hh,add_comm]
  exact (sub_add_cancel _ _).symm

lemma trace_normal (h : Constrained L U)
    (he : ∀ X : Point, L X = r • X + (T ⬝ᵥ X) • w) :
    T ⬝ᵥ (w ⨯₃ U) = 0 := by
  have hh := h.2
  simp only [he,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,dot_axis,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
  have h₀ (i : Fin 3) : (axis i ⨯₃ U) i = 0 := by
    rw [← dot_axis (axis i ⨯₃ U) i,dotProduct_comm,dot_self_cross]
  simp only [h₀,mul_zero,zero_add] at hh
  exact (dot₃ _ _).trans hh

theorem reflection (hu : Constrained L U) (hv : Constrained L V) (ht : U ⨯₃ V ≠ 0) :
    ∀ X : Point, L X = slope L U • X -
      (2 * slope L U / ((U ⨯₃ V) ⬝ᵥ (U ⨯₃ V)) * ((U ⨯₃ V) ⬝ᵥ X)) • (U ⨯₃ V) := by
  let T := U ⨯₃ V
  have hn : T ⬝ᵥ T ≠ 0 := mt dotProduct_self_eq_zero.mp ht
  obtain ⟨h₁,h₂,h₃⟩ := horizontal_laws hu hv ht
  obtain ⟨w,hw⟩ := vertical_part h₁ h₂ ht
  have hz : T ⨯₃ w = 0 := by
    apply perpendicular_triple (u := U) (v := V) (w := T) hn
    · rw [triple_product_permutation U T w]
      exact trace_normal hu hw
    · rw [triple_product_permutation V T w]
      exact trace_normal hv hw
    exact dot_self_cross _ _
  obtain ⟨s,hs⟩ := parallel hz ht
  change L T ⬝ᵥ T = -(slope L U * (T ⬝ᵥ T)) at h₃
  have he : L T = slope L U • T + (T ⬝ᵥ T) • w := hw T
  rw [he,hs,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct] at h₃
  simp only [smul_eq_mul] at h₃
  have h₄ : s = -(2 * slope L U / (T ⬝ᵥ T)) := by
    rw [← neg_div,eq_div_iff hn]
    apply mul_left_cancel₀ hn
    linarith
  intro X
  rw [hw X,hs,h₄,smul_smul,mul_neg,neg_smul,← sub_eq_add_neg,mul_comm]

end Heat.Helmholtz
