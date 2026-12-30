module

public import Heat.Helmholtz.Connection

@[expose] public section

/-! Differentiation of the transport equation for a gradient gives a symmetric
trace-free constraint on the defect of the angular velocity. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {T W : Point → Point} {x : Point} {a b f : Scalar}

structure Transport (T W : Point → Point) (f : Scalar) (x : Point) : Prop where
  anaT : AnalyticAt ℝ T x
  anaW : AnalyticAt ℝ W x
  ana : AnalyticAt ℝ f x
  base : ∀ u, D u T x = (W x ⨯₃ u) + gauge T W u x • T x
  along : ∀ᶠ y in 𝓝 x, W y ⨯₃ gradient f y = adv T (gradient f) y
  lap : D (T x) (laplacian f) x = 0

lemma BasicPair.left_transport (h : BasicPair a b x) :
    Transport (tangent a b) (angular a b) a x :=
  ⟨h.anaT,h.anaW,h.left,h.tangent_deriv,h.near.mono (fun _ hy => hy.left_equation),
    h.basic.self_of_nhds.2.1⟩

lemma BasicPair.right_transport (h : BasicPair a b x) :
    Transport (tangent a b) (angular a b) b x :=
  ⟨h.anaT,h.anaW,h.right,h.tangent_deriv,h.near.mono (fun _ hy => hy.right_equation),
    h.basic.self_of_nhds.2.2⟩

abbrev axis (i : Fin 3) : Point := Pi.single i 1

@[simp] lemma dot_axis (v : Point) (i : Fin 3) : v ⬝ᵥ axis i = v i := by simp [axis]

lemma lap_trace (h : AnalyticAt ℝ f x) :
    laplacian f x = D (axis 0) (gradient f) x 0 + D (axis 1) (gradient f) x 1 +
      D (axis 2) (gradient f) x 2 := by
  have he (i : Fin 3) : coordinate i (coordinate i f) x = D (axis i) (gradient f) x i := by
    exact ((partial_at (anaCoord (anaGrad h) i).differentiableAt i).deriv).trans
      (D_coord (axis i) (anaGrad h) i)
  simp only [laplacian,Pi.add_apply,he]

lemma D_lap_trace (h : AnalyticAt ℝ f x) (u : Point) :
    D u (laplacian f) x = D u (D (axis 0) (gradient f)) x 0 +
      D u (D (axis 1) (gradient f)) x 1 + D u (D (axis 2) (gradient f)) x 2 := by
  have he := h.eventually_analyticAt.mono fun _ hy => lap_trace hy
  have ha (i : Fin 3) := anaCoord (anaD (anaGrad h) (axis i)) i
  have hh : laplacian f =ᶠ[𝓝 x] fun y =>
      D (axis 0) (gradient f) y 0 + D (axis 1) (gradient f) y 1 + D (axis 2) (gradient f) y 2 := he
  rw [D_congr u hh,D_add u (anaAdd (ha 0) (ha 1)) (ha 2),D_add u (ha 0) (ha 1),
    D_coord u (anaD (anaGrad h) _),D_coord u (anaD (anaGrad h) _),
    D_coord u (anaD (anaGrad h) _)]

lemma skew_trace (h : AnalyticAt ℝ f x) (w : Point) :
    (w ⨯₃ D (axis 0) (gradient f) x) 0 + (w ⨯₃ D (axis 1) (gradient f) x) 1 +
      (w ⨯₃ D (axis 2) (gradient f) x) 2 = 0 := by
  have he (i j : Fin 3) : D (axis i) (gradient f) x j = D (axis j) (gradient f) x i := by
    simpa only [dot_axis] using D_grad_symm (axis i) (axis j) h
  simp only [cross_apply, Matrix.cons_val, he 0 1,he 0 2,he 1 2]
  ring

def Constrained (L : Point →ₗ[ℝ] Point) (U : Point) : Prop :=
  (∀ u v : Point, (L u ⨯₃ U) ⬝ᵥ v = (L v ⨯₃ U) ⬝ᵥ u) ∧
    (L (axis 0) ⨯₃ U) 0 + (L (axis 1) ⨯₃ U) 1 + (L (axis 2) ⨯₃ U) 2 = 0

namespace Transport
variable (h : Transport T W f x)
include h

lemma Hessian (u : Point) :
    D (T x) (D u (gradient f)) x = (defect T W x u ⨯₃ gradient f x) +
      (W x ⨯₃ D u (gradient f) x) - D (W x ⨯₃ u) (gradient f) x := by
  have he : (fun y => W y ⨯₃ gradient f y) =ᶠ[𝓝 x] adv T (gradient f) := h.along
  have hd := D_congr u he
  rw [D_cross u h.anaW (anaGrad h.ana),D_adv_comm u h.anaT (anaGrad h.ana),
    h.base u, D_vec_add,D_vec_smul, angular_deriv T W x u,map_add,
    LinearMap.add_apply,map_smul,LinearMap.smul_apply,h.along.self_of_nhds] at hd
  change _ + gauge T W u x • D (T x) (gradient f) x + _ = _ at hd
  apply eq_sub_iff_add_eq.mpr
  rw [← add_left_inj (gauge T W u x • D (T x) (gradient f) x)]
  calc
    _ = D (W x ⨯₃ u) (gradient f) x + gauge T W u x • D (T x) (gradient f) x +
        D (T x) (D u (gradient f)) x := by abel
    _ = _ := by rw [← hd]; abel

lemma symm (u v : Point) :
    (defect T W x u ⨯₃ gradient f x) ⬝ᵥ v = (defect T W x v ⨯₃ gradient f x) ⬝ᵥ u := by
  have he : (fun y => D u (gradient f) y ⬝ᵥ v) =ᶠ[𝓝 x] (fun y => D v (gradient f) y ⬝ᵥ u) :=
    h.ana.eventually_analyticAt.mono fun _ hy => D_grad_symm u v hy
  have hd := D_congr (T x) he
  rw [D_dot _ (anaD (anaGrad h.ana) u) (B := fun _ => v) analyticAt_const,
    D_dot _ (anaD (anaGrad h.ana) v) (B := fun _ => u) analyticAt_const,D_const,D_const,
    dotProduct_zero,dotProduct_zero,add_zero,add_zero,h.Hessian u,h.Hessian v,
    sub_dotProduct,sub_dotProduct,add_dotProduct,add_dotProduct,
    D_grad_symm (W x ⨯₃ u) v h.ana,D_grad_symm (W x ⨯₃ v) u h.ana,
    skew_dot (W x) _ v,skew_dot (W x) _ u,
    dotProduct_comm (W x ⨯₃ v),dotProduct_comm (W x ⨯₃ u)] at hd
  linarith

lemma diagonal (i : Fin 3) :
    D (T x) (D (axis i) (gradient f)) x i =
      (defect T W x (axis i) ⨯₃ gradient f x) i +
      2 * (W x ⨯₃ D (axis i) (gradient f) x) i := by
  rw [← dot_axis (D (T x) (D (axis i) (gradient f)) x) i, h.Hessian,sub_dotProduct,add_dotProduct,
    D_grad_symm (W x ⨯₃ axis i) (axis i) h.ana, dotProduct_comm _ (W x ⨯₃ axis i),
    skew_dot (W x) (axis i), dot_axis, dot_axis]
  ring

theorem constraint : Constrained (defect T W x) (gradient f x) := by
  refine ⟨h.symm, ?_⟩
  have hz := h.lap
  rw [D_lap_trace h.ana,h.diagonal,h.diagonal,h.diagonal] at hz
  linarith [skew_trace h.ana (W x)]

end Transport

end Heat.Helmholtz
