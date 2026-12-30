module

public import Heat.Helmholtz.SymbolGram

@[expose] public section

/-! The mixed part of the complex second derivative and a three-candidate set of null directions. -/

noncomputable section
namespace Heat.Helmholtz.Symbol
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Bivariate (step step_analytic step_second)


open Complex

variable {x : Point} {a b f : Scalar} {B : Set Point} {u v : Point}

def line (u v : Point) (f : Scalar) (x : Point) :=
  ((D u f x:ℝ):ℂ) + I*((D v f x:ℝ):ℂ)

def square (u v : Point) (f : Scalar) (x : Point) :=
  ((D u (D u f) x - D v (D v f) x:ℝ):ℂ) + 2*I*((D v (D u f) x:ℝ):ℂ)

def IsNull (u v : Point) : Prop := u ⬝ᵥ v = 0 ∧ u ⬝ᵥ u = v ⬝ᵥ v ∧ v ≠ 0

def offHorizontal (a b : Scalar) (x u v : Point) : Prop :=
  ((tangent a b x ⬝ᵥ u:ℝ):ℂ) + I*((tangent a b x ⬝ᵥ v:ℝ):ℂ) ≠ 0

def menu (a b : Scalar) (x : Point) : Set Point :=
  {gradient a x, gradient b x, gradient a x + gradient b x}

lemma first_row (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    first a b x =
      ![D (tangent a b x) (gradient a) x ⬝ᵥ gradient a x +
          gradient a x ⬝ᵥ D (tangent a b x) (gradient a) x,
        D (tangent a b x) (gradient a) x ⬝ᵥ gradient b x +
          gradient a x ⬝ᵥ D (tangent a b x) (gradient b) x,
        D (tangent a b x) (gradient b) x ⬝ᵥ gradient b x +
          gradient b x ⬝ᵥ D (tangent a b x) (gradient b) x] := by
  ext i
  change D (tangent a b x) (gram a b) x i = _
  rw [← D_coord _ (anaGram ha hb)]
  fin_cases i
  · exact D_dot _ (anaGrad ha) (anaGrad ha)
  · exact D_dot _ (anaGrad ha) (anaGrad hb)
  exact D_dot _ (anaGrad hb) (anaGrad hb)

lemma gradient_second (hf : AnalyticAt ℝ f x) (u v : Point) :
    D v (D u f) x = D v (gradient f) x ⬝ᵥ u := by
  have he : D u f =ᶠ[𝓝 x] fun y => gradient f y ⬝ᵥ u :=
    hf.eventually_analyticAt.mono fun _ hy => D_grad _ hy
  rw [D_congr v he,D_dot _ (anaGrad hf) (B := fun _ => u) analyticAt_const,D_const,
    dotProduct_zero,add_zero]

lemma menu_orthogonal (hu : u ∈ menu a b x) : u ⬝ᵥ tangent a b x = 0 := by
  simp only [menu,mem_insert_iff,mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl <;>
    simp [tangent,add_dotProduct,dot_self_cross,dot_cross_self]

lemma null_choice (hr : regular a b x) (hu : u ∈ menu a b x) (hn : u ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ IsNull u (k • tangent a b x) ∧ offHorizontal a b x u (k • tangent a b x) := by
  have hv : tangent a b x ≠ 0 := hr
  have hv' := dot_pos hv
  have hs := div_pos (dot_pos hn) hv'
  let k := Real.sqrt ((u ⬝ᵥ u)/(tangent a b x ⬝ᵥ tangent a b x))
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hk' : k^2 = (u ⬝ᵥ u)/(tangent a b x ⬝ᵥ tangent a b x) := Real.sq_sqrt hs.le
  refine ⟨k,hk,⟨?_,?_,smul_ne_zero hk hv⟩,?_⟩
  · rw [dotProduct_smul,menu_orthogonal hu,smul_zero]
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,
      hk',div_mul_cancel₀ _ hv'.ne']
  intro hz
  have h := congrArg Complex.im hz
  simp [dotProduct_smul,smul_eq_mul,hk,hv'.ne'] at h

lemma detecting_direction (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hn : deviation a b x ≠ 0) :
    ∃ u ∈ menu a b x, ∃ k : ℝ, k ≠ 0 ∧ IsNull u (k • tangent a b x) ∧
      offHorizontal a b x u (k • tangent a b x) ∧
      D u a x * D (k • tangent a b x) (D u b) x - D u b x * D (k • tangent a b x) (D u a) x ≠ 0 := by
  have hr := deviation_ne_regular hn
  rw [deviation,first_row ha hb] at hn
  obtain ⟨u,hu,he⟩ := response_detect hr hn
  have hu' : u ≠ 0 := by
    intro hz
    simp [response,hz] at he
  obtain ⟨k,hk,hv,hw⟩ := null_choice hr hu hu'
  refine ⟨u,hu,k,hk,hv,hw,?_⟩
  rw [D_vec_smul,D_vec_smul,smul_eq_mul,smul_eq_mul,gradient_second ha,gradient_second hb,
    D_grad _ ha,D_grad _ hb]
  rw [mul_left_comm _ k,mul_left_comm _ k,← mul_sub]
  exact mul_ne_zero hk he

end Heat.Helmholtz.Symbol
