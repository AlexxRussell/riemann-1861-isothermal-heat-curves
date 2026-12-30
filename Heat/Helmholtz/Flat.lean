module

public import Heat.Helmholtz.SpinDerivative

@[expose] public section

/-! Commutation of the mixed spatial derivatives forces the scalar defect to
vanish.  No integration or choice of primitive of the connection is needed. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b : Scalar} {x u v : Point}

namespace BasicPair

variable (h : BasicPair a b x)
include h

lemma second_spin (hu : tangent a b x ⬝ᵥ u = 0) (hv : tangent a b x ⬝ᵥ v = 0) :
    D u (D v (angular a b)) x ⬝ᵥ tangent a b x =
      (D u (gauge (tangent a b) (angular a b) v) x +
        gauge (tangent a b) (angular a b) v x * gauge (tangent a b) (angular a b) u x) *
        (angular a b x ⬝ᵥ tangent a b x) -
        2 * dilation a b x * ((angular a b x ⨯₃ u) ⬝ᵥ v) := by
  let T := tangent a b
  let W := angular a b
  let e := dilation a b
  let m := factor a b
  let g := gauge T W
  have ht : AnalyticAt ℝ T x := h.anaT
  have hw : AnalyticAt ℝ W x := h.anaW
  have he : AnalyticAt ℝ e x := h.anaDilation
  have hm : AnalyticAt ℝ m x := h.anaFactor
  have hg : AnalyticAt ℝ (g v) x := h.anaG v
  have h₁ : AnalyticAt ℝ (fun _ : Point => v) x := analyticAt_const
  have h₂ := anaDot ht h₁
  have h₃ := anaMul hm h₂
  have h₄ := anaSub (anaSmul he h₁) (anaSmul h₃ ht)
  have h₅ : D v W =ᶠ[𝓝 x] fun y =>
      e y • v - (m y * (T y ⬝ᵥ v)) • T y + g v y • W y :=
    h.near.mono fun _ hy => hy.angular_eq v
  have hd : D u (D v W) x =
      (D u e x • v - (m x * (D u T x ⬝ᵥ v)) • T x) +
      (D u (g v) x • W x + g v x • D u W x) := by
    rw [D_congr u h₅, D_add u h₄ (anaSmul hg hw),
      D_sub u (anaSmul he h₁) (anaSmul h₃ ht), D_smul u he h₁, D_smul u h₃ ht,
      D_smul u hg hw, D_mul u hm h₂, D_dot u ht h₁, D_const, dotProduct_zero]
    simp only [show T x ⬝ᵥ v = 0 from hv,mul_zero,zero_add,add_zero,smul_zero,zero_smul]
  have hd' : D u W x = e x • u + g u x • W x := by
    simpa only [hu,mul_zero,zero_smul,sub_zero] using h.angular_eq u
  have hd'' : D u T x ⬝ᵥ v = (W x ⨯₃ u) ⬝ᵥ v := by
    rw [h.tangent_deriv,add_dotProduct,smul_dotProduct,hv,smul_zero,add_zero]
  have hf : m x * (T x ⬝ᵥ T x) = 2 * e x := div_mul_cancel₀ _ h.norm_ne
  change D u (D v W) x ⬝ᵥ T x = (D u (g v) x + g v x * g u x) * (W x ⬝ᵥ T x) -
    2 * e x * ((W x ⨯₃ u) ⬝ᵥ v)
  rw [hd,hd',hd'']
  simp only [add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm u (T x),dotProduct_comm v (T x),
    show T x ⬝ᵥ u = 0 from hu,show T x ⬝ᵥ v = 0 from hv]
  rw [← hf]
  ring

lemma dilation_pitch : dilation a b x * (angular a b x ⬝ᵥ tangent a b x) = 0 := by
  have hu : tangent a b x ⬝ᵥ gradient a x = 0 :=
    (dotProduct_comm _ _).trans (dot_self_cross _ _)
  have hv : tangent a b x ⬝ᵥ gradient b x = 0 :=
    (dotProduct_comm _ _).trans (dot_cross_self _ _)
  have hd := h.second_spin hu hv
  rw [D_comm _ _ h.anaW,h.second_spin hv hu,
    cross_dot _ (gradient b x) (gradient a x),cross_dot _ (gradient a x) (gradient b x),
    ← cross_anticomm (gradient a x) (gradient b x),dotProduct_neg] at hd
  have he := h.gauge_curvature
  unfold commutator at he
  unfold tangent at hd he ⊢
  linear_combination ((angular a b x ⬝ᵥ (gradient a x ⨯₃ gradient b x)) * he + hd) / 6

theorem dilation_zero : dilation a b x = 0 := by
  by_contra hn
  have hz : (fun y => angular a b y ⬝ᵥ tangent a b y) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [h.near,h.anaDilation.continuousAt.eventually_ne hn] with y hy hy'
    exact (mul_eq_zero.mp hy.dilation_pitch).resolve_left hy'
  have hh : angular a b x ⬝ᵥ tangent a b x = 0 := hz.self_of_nhds
  have hd := D_congr (tangent a b x) hz
  have he : factor a b x * (tangent a b x ⬝ᵥ tangent a b x) = 2 * dilation a b x :=
    div_mul_cancel₀ _ h.norm_ne
  rw [D_dot _ h.anaW h.anaT,D_const,h.angular_eq,h.tangent_deriv,he] at hd
  simp only [add_dotProduct,sub_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
    dot_self_cross,hh,smul_eq_mul] at hd
  exact mul_ne_zero hn h.norm_ne (by linarith)

theorem flat (u : Point) : D u (angular a b) x =
    gauge (tangent a b) (angular a b) u x • angular a b x := by
  simp only [h.angular_eq,factor,h.dilation_zero,mul_zero,zero_div,zero_mul,zero_smul,
    sub_zero,zero_add]

end BasicPair

end Heat.Helmholtz
