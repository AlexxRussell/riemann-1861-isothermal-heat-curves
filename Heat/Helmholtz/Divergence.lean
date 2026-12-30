module

public import Heat.Helmholtz.Depends

@[expose] public section

/-! The ordinary divergence in the fixed Cartesian frame. A local analytic
function with vanishing derivative has a constant germ. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Point → Point} {a f : Scalar} {x : Point} {S : Set Point}

lemma constant_germ {F : Point → E}
    (h : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ F y ∧ ∀ u, D u F y = 0) :
    ∀ᶠ y in 𝓝 x, F y = F x := by
  obtain ⟨U,ho,hc,hx,hh⟩ := neighborhood_ball h
  have hd : DifferentiableOn ℝ F U := fun y hy => (hh y hy).1.differentiableAt.differentiableWithinAt
  have hz : EqOn (fderiv ℝ F) 0 U := by
    intro y hy
    exact ContinuousLinearMap.ext (hh y hy).2
  obtain ⟨r,hr⟩ := ho.exists_is_const_of_fderiv_eq_zero hc hd hz
  exact (ho.eventually_mem hx).mono fun y hy => (hr y hy).trans (hr x hx).symm

lemma constant_scalar (hc : IsPreconnected S) (hx : x ∈ S) (hf : AnalyticOnNhd ℝ f S)
    (h : ∀ᶠ y in 𝓝 x, gradient f y = 0) : Constant S f := by
  have ee : f =ᶠ[𝓝 x] fun _ => f x := by
    apply constant_germ
    filter_upwards [(hf x hx).eventually_analyticAt,h] with y hy hy'
    exact ⟨hy,fun u => by rw [D_grad u hy,hy',zero_dotProduct]⟩
  exact ⟨f x,fun _ hy => hf.eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℝ (fun _ => f x) S from fun _ _ => analyticAt_const) hc hx ee hy⟩

lemma regular_value (ho : IsOpen S) (hc : IsPreconnected S) (hn : S.Nonempty)
    (hf : AnalyticOnNhd ℝ f S) (h : ¬ Constant S f) : ∃ x ∈ S, gradient f x ≠ 0 := by
  by_contra! hh
  obtain ⟨x,hx⟩ := hn
  exact h (constant_scalar hc hx hf ((ho.eventually_mem hx).mono hh))

def divergence (A : Point → Point) (x : Point) :=
  D (axis 0) A x 0 + D (axis 1) A x 1 + D (axis 2) A x 2

lemma anaDivergence (h : AnalyticAt ℝ A x) : AnalyticAt ℝ (divergence A) x :=
  anaAdd (anaAdd (anaCoord (anaD h (axis 0)) 0) (anaCoord (anaD h (axis 1)) 1))
    (anaCoord (anaD h (axis 2)) 2)

lemma divergence_grad (h : AnalyticAt ℝ f x) : divergence (gradient f) x = laplacian f x :=
  (lap_trace h).symm

lemma divergence_congr (h : A =ᶠ[𝓝 x] B) : divergence A x = divergence B x := by
  simp only [divergence,D_congr _ h]

lemma divergence_smul (ha : AnalyticAt ℝ f x) (hA : AnalyticAt ℝ A x) :
    divergence (fun y => f y • A y) x = gradient f x ⬝ᵥ A x + f x * divergence A x := by
  simp only [divergence,D_smul _ ha hA, Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    D_grad _ ha,dot_axis]
  rw [dot₃]
  ring

lemma D_divergence (u : Point) (h : AnalyticAt ℝ A x) :
    D u (divergence A) x = D u (D (axis 0) A) x 0 + D u (D (axis 1) A) x 1 +
      D u (D (axis 2) A) x 2 := by
  have h₁ (i : Fin 3) := anaCoord (anaD h (axis i)) i
  unfold divergence
  rw [D_add u (anaAdd (h₁ 0) (h₁ 1)) (h₁ 2),D_add u (h₁ 0) (h₁ 1),
    D_coord u (anaD h _), D_coord u (anaD h _), D_coord u (anaD h _)]

end Heat.Helmholtz
