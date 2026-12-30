module

public import Heat.Helmholtz.Calculus

@[expose] public section

/-! Basic Gram data determine an angular velocity. This uses only the values
of the two gradients and their derivatives along the common level curve. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {U V P Q x : Point} {a b : Scalar}

def spin (U V P Q : Point) : Point :=
  let T := U ⨯₃ V
  (T ⬝ᵥ T)⁻¹ • ((Q ⬝ᵥ T) • U - (P ⬝ᵥ T) • V + (P ⬝ᵥ V) • T)

lemma spin_laws (ht : U ⨯₃ V ≠ 0) (hp : P ⬝ᵥ U = 0) (hq : Q ⬝ᵥ V = 0)
    (he : P ⬝ᵥ V + Q ⬝ᵥ U = 0) :
    spin U V P Q ⨯₃ U = P ∧ spin U V P Q ⨯₃ V = Q := by
  let T := U ⨯₃ V
  have hn : T ⬝ᵥ (U ⨯₃ V) ≠ 0 := mt dotProduct_self_eq_zero.mp ht
  have hn' : T ⬝ᵥ T ≠ 0 := hn
  have hu : U ⬝ᵥ T = 0 := dot_self_cross _ _
  have hv : V ⬝ᵥ T = 0 := dot_cross_self _ _
  have h₁ : spin U V P Q ⨯₃ U =
      (T ⬝ᵥ T)⁻¹ • ((P ⬝ᵥ T) • T + (P ⬝ᵥ V) • (T ⨯₃ U)) := by
    change ((T ⬝ᵥ T)⁻¹ • ((Q ⬝ᵥ T) • U - (P ⬝ᵥ T) • V + (P ⬝ᵥ V) • T)) ⨯₃ U = _
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,cross_self,smul_zero,← cross_anticomm U V,smul_neg,zero_sub,
      neg_neg,T]
  have h₂ : spin U V P Q ⨯₃ V =
      (T ⬝ᵥ T)⁻¹ • ((Q ⬝ᵥ T) • T + (P ⬝ᵥ V) • (T ⨯₃ V)) := by
    change ((T ⬝ᵥ T)⁻¹ • ((Q ⬝ᵥ T) • U - (P ⬝ᵥ T) • V + (P ⬝ᵥ V) • T)) ⨯₃ V = _
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,cross_self,smul_zero,sub_zero,T]
  constructor
  · apply sub_eq_zero.mp
    apply perpendicular_triple hn
    · rw [dotProduct_sub,dot_cross_self,dotProduct_comm,hp,sub_zero]
    · rw [dotProduct_sub,h₁,dotProduct_smul,dotProduct_add,dotProduct_smul,
        dotProduct_smul,hv,smul_zero,zero_add,triple_product_permutation V T U]
      simp only [smul_eq_mul]
      rw [dotProduct_comm V P]
      change (T ⬝ᵥ T)⁻¹ * (P ⬝ᵥ V * (T ⬝ᵥ T)) - P ⬝ᵥ V = 0
      field_simp
      ring
    rw [dotProduct_sub,h₁,dotProduct_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul, dot_self_cross,smul_zero,add_zero,dotProduct_comm T P]
    simp only [smul_eq_mul]
    field_simp
    ring
  apply sub_eq_zero.mp
  apply perpendicular_triple hn
  · rw [dotProduct_sub,h₂,dotProduct_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul,hu,smul_zero,zero_add,triple_product_permutation U T V,← cross_anticomm U V,
      dotProduct_neg, dotProduct_comm U Q]
    simp only [smul_eq_mul]
    change (T ⬝ᵥ T)⁻¹ * (P ⬝ᵥ V * -(T ⬝ᵥ T)) - Q ⬝ᵥ U = 0
    field_simp
    linarith
  · rw [dotProduct_sub,dot_cross_self,dotProduct_comm,hq,sub_zero]
  rw [dotProduct_sub,h₂,dotProduct_smul,dotProduct_add,dotProduct_smul,
    dotProduct_smul, dot_self_cross,smul_zero,add_zero,dotProduct_comm T Q]
  simp only [smul_eq_mul]
  field_simp
  ring

def angular (a b : Scalar) (x : Point) :=
  spin (gradient a x) (gradient b x) (Z a b (gradient a) x) (Z a b (gradient b) x)

lemma anaAngular (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hr : regular a b x) :
    AnalyticAt ℝ (angular a b) x := by
  have ht := anaTangent ha hb
  have hp := anaZ ha hb (anaGrad ha)
  have hq := anaZ ha hb (anaGrad hb)
  have hn : tangent a b x ⬝ᵥ tangent a b x ≠ 0 := mt dotProduct_self_eq_zero.mp hr
  exact anaSmul ((anaDot ht ht).inv hn) (anaAdd
    (anaSub (anaSmul (anaDot hq ht) (anaGrad ha)) (anaSmul (anaDot hp ht) (anaGrad hb)))
    (anaSmul (anaDot hp (anaGrad hb)) ht))

lemma angular_laws (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hr : regular a b x)
    (hg : first a b x = 0) :
    angular a b x ⨯₃ gradient a x = Z a b (gradient a) x ∧
    angular a b x ⨯₃ gradient b x = Z a b (gradient b) x := by
  have h (i : Fin 3) : D (tangent a b x) (fun y => gram a b y i) x = 0 :=
    (D_coord _ (anaGram ha hb) i).trans (congrFun hg i)
  let U := gradient a
  let V := gradient b
  let u := tangent a b x
  have h₁ : D u (fun y => U y ⬝ᵥ U y) x = 0 := h 0
  have h₂ : D u (fun y => V y ⬝ᵥ V y) x = 0 := h 2
  have h₃ : D u (fun y => U y ⬝ᵥ V y) x = 0 := h 1
  rw [D_dot u (anaGrad ha) (anaGrad ha),dotProduct_comm (gradient a x)] at h₁
  rw [D_dot u (anaGrad hb) (anaGrad hb),dotProduct_comm (gradient b x)] at h₂
  rw [D_dot u (anaGrad ha) (anaGrad hb),dotProduct_comm (gradient a x)] at h₃
  exact spin_laws hr (add_self_eq_zero.mp h₁) (add_self_eq_zero.mp h₂) h₃

end Heat.Helmholtz
