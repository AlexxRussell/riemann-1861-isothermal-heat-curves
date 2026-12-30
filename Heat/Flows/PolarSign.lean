module

public import Heat.Flows.PolarChart
public import Heat.Flows.LineDeterminant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Polar
open Heat.Weighted
open scoped ContDiff

variable {B : Set Point} {p c : Point} {θ : Scalar} {k ρ : ℝ}

open Snapshot Changing

lemma direction_disc (q : Labels) : disc (symbol q) = q 1 ^ 2 - 1 := by
  simp [disc,symbol]

def coefficient : Scalar := fun z => 1 / (r z)^2

namespace Branch
variable (h : Branch B θ) (hk : 0 < k) (hp : p ∈ B)

include h hk hp

lemma sign_region (ε : ℝ) : p ∈ region θ (height k) B ε ↔ 0 < ε * (height k p ^ 2 - 1) := by
  rw [(h.chart hk).region_iff hp,direction_disc]
  rfl

lemma radial_speed : Heat.Helmholtz.Z θ (height k) r p = sinh (k*p 2) / (r p)^2 := by
  have hr := h.away _ hp
  rw [Heat.Helmholtz.Z_scalar _ _ (radial_analytic hr).differentiableAt,
    Heat.Helmholtz.tangent]
  have he := congrArg (fun v => gradient r p ⬝ᵥ gradient θ p ⨯₃ v) (height_grad hk hr)
  simp only [map_add,map_smul,dotProduct_add,dotProduct_smul,dot_cross_self,smul_eq_mul] at he
  have hd : gradient r p ⬝ᵥ gradient θ p ⨯₃ ![0,0,1] = 1 / r p := by
    rw [grad_radius hr,h.grad hp,cross_apply,dot₃]
    simp only [Matrix.cons_val,mul_zero,mul_one,sub_zero,zero_sub,add_zero,neg_div,neg_neg]
    rw [← h.x p hp,← h.y p hp]
    field_simp
    linarith [cos_sq_add_sin_sq (θ p)]
  rw [hd] at he
  field_simp at he ⊢
  linarith

lemma coefficient_speed :
    Heat.Helmholtz.Z θ (height k) coefficient p = -2*sinh (k*p 2)/(r p)^5 := by
  have hr := h.away _ hp
  have ha := (radial_analytic hr).differentiableAt
  have hd : DifferentiableAt ℝ coefficient p := by
    unfold coefficient
    simp only [one_div,pow_two]
    exact (ha.mul ha).inv (mul_pos hr hr).ne'
  have h₁ := Heat.Helmholtz.Z_line θ (height k) ha
  have ht := ((h₁.pow 2).inv (by simp [hr.ne']))
  have hg := Heat.Helmholtz.Z_line θ (height k) hd
  simp only [show coefficient = (fun z => ((r z)^2)⁻¹) by funext z; simp [coefficient]] at hg
  have hh := hg.unique ht
  unfold coefficient
  simp only [one_div]
  rw [hh,h.radial_speed hk hp]
  simp only [Heat.Helmholtz.traceLine_zero]
  norm_num
  field_simp

theorem jet : jetDisc θ (height k) p =
    (-2*sinh (k*p 2)/(r p)^5)^2 * (height k p ^ 2 - 1) := by
  have hr := h.away _ hp
  have ha := (radial_analytic hr).differentiableAt
  have hd : DifferentiableAt ℝ coefficient p := by
    unfold coefficient
    simp only [one_div,pow_two]
    exact (ha.mul ha).inv (mul_pos hr hr).ne'
  rw [(h.chart hk).determinant hp hd (fun _ hy => h.gram_eq hk (Heat.Helmholtz.on_arc hy).1),
    direction_disc,h.coefficient_speed hk hp]
  rfl

end Branch
end Polar
end Heat.Flows
