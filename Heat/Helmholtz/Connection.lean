module

public import Heat.Helmholtz.Angular

@[expose] public section

/-! An analytic first-order system for the tangent field.
The scalar coefficient is linear in the differentiating direction. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {T W : Point → Point} {x : Point} {a b : Scalar}

def gauge (T W : Point → Point) (u : Point) (x : Point) : ℝ :=
  ((D u T x - (W x ⨯₃ u)) ⬝ᵥ T x) / (T x ⬝ᵥ T x)

lemma gauge_add (T W : Point → Point) (x u v : Point) :
    gauge T W (u + v) x = gauge T W u x + gauge T W v x := by
  simp only [gauge, D_vec_add, map_add, sub_dotProduct, add_dotProduct]
  ring

lemma gauge_smul (T W : Point → Point) (x u : Point) (r : ℝ) :
    gauge T W (r • u) x = r * gauge T W u x := by
  simp only [gauge, D_vec_smul, map_smul, sub_dotProduct, smul_dotProduct,smul_eq_mul]
  ring

def defect (T W : Point → Point) (x : Point) : Point →ₗ[ℝ] Point where
  toFun := fun u => D u W x - gauge T W u x • W x
  map_add' u v := by rw [gauge_add, D_vec_add, add_smul,sub_add_sub_comm]
  map_smul' r u := by
    simp only [RingHom.id_apply,gauge_smul,D_vec_smul,smul_sub,mul_smul]

lemma angular_deriv (T W : Point → Point) (x u : Point) :
    D u W x = defect T W x u + gauge T W u x • W x :=
  (sub_add_cancel _ _).symm

lemma anaGauge (ht : AnalyticAt ℝ T x) (hw : AnalyticAt ℝ W x) (hn : T x ≠ 0) (u : Point) :
    AnalyticAt ℝ (gauge T W u) x :=
  anaDiv (anaDot (anaSub (anaD ht u) (anaCross hw analyticAt_const)) ht)
    (anaDot ht ht) (mt dotProduct_self_eq_zero.mp hn)

lemma tangent_remainder (ha : AnalyticAt ℝ a x) (ht : AnalyticAt ℝ T x)
    (he : ∀ᶠ y in 𝓝 x, T y ⬝ᵥ gradient a y = 0)
    (hw : W x ⨯₃ gradient a x = adv T (gradient a) x) (u : Point) :
    gradient a x ⬝ᵥ (D u T x - (W x ⨯₃ u)) = 0 := by
  have hh := D_congr u (show (fun y => T y ⬝ᵥ gradient a y) =ᶠ[𝓝 x] (fun _ => 0) from he)
  rw [D_dot u ht (anaGrad ha),D_const,dotProduct_comm (T x),D_grad_symm _ _ ha] at hh
  unfold adv at hw
  rw [dotProduct_sub,dotProduct_comm,dotProduct_comm (gradient a x),skew_dot,hw,sub_neg_eq_add]
  exact hh

structure BasicPair (a b : Scalar) (x : Point) : Prop where
  left : AnalyticAt ℝ a x
  right : AnalyticAt ℝ b x
  reg : regular a b x
  basic : ∀ᶠ y in 𝓝 x, first a b y = 0 ∧
    Z a b (laplacian a) y = 0 ∧ Z a b (laplacian b) y = 0

namespace BasicPair

variable (h : BasicPair a b x)
include h

lemma near : ∀ᶠ y in 𝓝 x, BasicPair a b y := by
  have hr : ∀ᶠ y in 𝓝 x, regular a b y :=
    (anaTangent h.left h.right).continuousAt.eventually_ne h.reg
  filter_upwards [h.left.eventually_analyticAt,h.right.eventually_analyticAt,hr,
    eventually_eventually_nhds.mpr h.basic] with y hy hy' hr' hd
  exact ⟨hy,hy',hr',hd⟩

lemma anaT : AnalyticAt ℝ (tangent a b) x := anaTangent h.left h.right

lemma anaW : AnalyticAt ℝ (angular a b) x := anaAngular h.left h.right h.reg

lemma anaG (u : Point) : AnalyticAt ℝ (gauge (tangent a b) (angular a b) u) x :=
  anaGauge h.anaT h.anaW h.reg u

lemma left_equation :
    angular a b x ⨯₃ gradient a x = adv (tangent a b) (gradient a) x :=
  (angular_laws h.left h.right h.reg h.basic.self_of_nhds.1).1

lemma right_equation :
    angular a b x ⨯₃ gradient b x = adv (tangent a b) (gradient b) x :=
  (angular_laws h.left h.right h.reg h.basic.self_of_nhds.1).2

lemma tangent_deriv (u : Point) :
    D u (tangent a b) x = (angular a b x ⨯₃ u) +
      gauge (tangent a b) (angular a b) u x • tangent a b x := by
  have h₁ := tangent_remainder h.left h.anaT
    (Eventually.of_forall (fun _ => (dotProduct_comm _ _).trans (dot_self_cross _ _)))
    h.left_equation u
  have h₂ := tangent_remainder h.right h.anaT
    (Eventually.of_forall (fun _ => (dotProduct_comm _ _).trans (dot_cross_self _ _)))
    h.right_equation u
  let R := D u (tangent a b) x - (angular a b x ⨯₃ u)
  have hp : tangent a b x ⨯₃ R = 0 := by
    unfold tangent R
    rw [cross_cross_eq_smul_sub_smul,h₁,h₂,zero_smul,zero_smul,sub_zero]
  obtain ⟨r,hr⟩ := parallel hp h.reg
  have hn : tangent a b x ⬝ᵥ tangent a b x ≠ 0 := mt dotProduct_self_eq_zero.mp h.reg
  have hg : gauge (tangent a b) (angular a b) u x = r := by
    change R ⬝ᵥ tangent a b x / (tangent a b x ⬝ᵥ tangent a b x) = r
    rw [hr,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀ _ hn]
  rw [hg,add_comm]
  exact sub_eq_iff_eq_add.mp hr

end BasicPair

end Heat.Helmholtz
