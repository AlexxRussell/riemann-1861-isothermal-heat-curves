module

public import Heat.Helmholtz.Defect

@[expose] public section

/-! Differential equations of the angular velocity and the tangent field. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b : Scalar} {x : Point} {T W : Point → Point}

def dilation (a b : Scalar) (x : Point) :=
  slope (defect (tangent a b) (angular a b) x) (gradient a x)

def factor (a b : Scalar) (x : Point) :=
  2 * dilation a b x / (tangent a b x ⬝ᵥ tangent a b x)

def commutator (T W : Point → Point) (u v x : Point) :=
  D u (gauge T W v) x - D v (gauge T W u) x

lemma mixed_tangent (ht : AnalyticAt ℝ T x) (hw : AnalyticAt ℝ W x) (hn : T x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, ∀ u : Point, D u T y = (W y ⨯₃ u) + gauge T W u y • T y)
    (u v : Point) :
    commutator T W u v x • T x = (defect T W x v ⨯₃ u) - (defect T W x u ⨯₃ v) := by
  have hd (u v : Point) :
      D u (D v T) x = (D u W x ⨯₃ v) + (D u (gauge T W v) x • T x +
        gauge T W v x • ((W x ⨯₃ u) + gauge T W u x • T x)) := by
    have he : D v T =ᶠ[𝓝 x] fun y => (W y ⨯₃ v) + gauge T W v y • T y :=
      h.mono fun _ hy => hy v
    have hg := anaGauge ht hw hn v
    have hv : AnalyticAt ℝ (fun _ : Point => v) x := analyticAt_const
    rw [D_congr u he,D_add u (anaCross hw hv) (anaSmul hg ht),D_cross u hw hv,D_const,
      map_zero,add_zero,D_smul u hg ht,h.self_of_nhds u]
  have he := D_comm u v ht
  rw [hd u v,hd v u] at he
  simp only [smul_add,smul_smul] at he
  rw [mul_comm (gauge T W v x)] at he
  simp only [commutator,sub_smul,defect,LinearMap.coe_mk,AddHom.coe_mk,map_sub,
    LinearMap.sub_apply,map_smul,LinearMap.smul_apply]
  apply sub_eq_zero.mp
  rw [← sub_eq_zero] at he
  convert he using 1
  abel

namespace BasicPair
variable (h : BasicPair a b x)
include h

lemma norm_ne : tangent a b x ⬝ᵥ tangent a b x ≠ 0 :=
  mt dotProduct_self_eq_zero.mp h.reg

lemma anaDilation : AnalyticAt ℝ (dilation a b) x := by
  let U := gradient a
  let T := tangent a b
  let W := angular a b
  have hu := anaGrad h.left
  have hg : AnalyticAt ℝ (fun y => gauge T W (U y) y) x :=
    anaDiv (anaDot (anaSub (anaAdv hu h.anaT) (anaCross h.anaW hu)) h.anaT)
      (anaDot h.anaT h.anaT) h.norm_ne
  have he : AnalyticAt ℝ (fun y => defect T W y (U y)) x :=
    anaSub (anaAdv hu h.anaW) (anaSmul hg h.anaW)
  have hn : U x ≠ 0 := by
    intro hz
    exact h.reg (by change U x ⨯₃ _ = 0; rw [hz,map_zero,LinearMap.zero_apply])
  exact anaDiv (anaDot he hu) (anaDot hu hu) (mt dotProduct_self_eq_zero.mp hn)

lemma anaFactor : AnalyticAt ℝ (factor a b) x :=
  anaDiv (anaMul analyticAt_const h.anaDilation) (anaDot h.anaT h.anaT) h.norm_ne

lemma defect_eq (u : Point) :
    defect (tangent a b) (angular a b) x u =
      dilation a b x • u - (factor a b x * (tangent a b x ⬝ᵥ u)) • tangent a b x :=
  reflection h.left_transport.constraint h.right_transport.constraint h.reg u

lemma angular_eq (u : Point) :
    D u (angular a b) x =
      dilation a b x • u - (factor a b x * (tangent a b x ⬝ᵥ u)) • tangent a b x +
        gauge (tangent a b) (angular a b) u x • angular a b x := by
  rw [angular_deriv (tangent a b) (angular a b),h.defect_eq]

lemma gauge_curvature :
    commutator (tangent a b) (angular a b) (gradient a x) (gradient b x) x =
      -(2 * dilation a b x) := by
  have he := mixed_tangent h.anaT h.anaW h.reg (h.near.mono fun _ hy => hy.tangent_deriv)
    (gradient a x) (gradient b x)
  have hu : tangent a b x ⬝ᵥ gradient a x = 0 :=
    (dotProduct_comm _ _).trans (dot_self_cross _ _)
  have hv : tangent a b x ⬝ᵥ gradient b x = 0 :=
    (dotProduct_comm _ _).trans (dot_cross_self _ _)
  simp only [h.defect_eq,hu,hv,mul_zero,zero_smul,sub_zero,map_smul,LinearMap.smul_apply,
    ← cross_anticomm (gradient a x) (gradient b x),smul_neg] at he
  apply smul_left_injective ℝ h.reg
  change _ • tangent a b x = _ • tangent a b x
  rw [he, neg_smul, two_mul, add_smul, neg_add]
  unfold tangent
  abel

end BasicPair

end Heat.Helmholtz
