module

public import Heat.Helmholtz.NullCubic
public import Heat.Helmholtz.NullCubicGraph

@[expose] public section

/-! The cubic satisfies the persistent null trace and determinant equations. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol Hol.Cube

variable {x : Point} {h : ℂ → ℂ} {a b : Scalar} {c : ℝ}

lemma cubic_sum (h : ℂ → ℂ) (x : Point) :
    cubicSlope h x + conj (cubicSlope h x) = 4*(inputA h x:ℂ) := by
  rw [first_value]
  apply Complex.ext <;> simp [cubicSlope]
  ring

lemma cubic_null (c : ℝ) (ha : AnalyticAt ℂ h (Hol.proj x)) :
    hermitian (inputA h) (inputB c h) cubicGraph x = 0 := by
  obtain ⟨hp,hq,hr⟩ := cubic_hess (pair (inputA h) (inputB c h) x)
  simp only [hermitian,hp,hq,hr,cubic_ratio c ha,map_mul,starRingEnd_self_apply]
  change ((-8*inputA h x:ℝ):ℂ) * E (inputA h) x * conj (E (inputA h) x) + _ + _ = 0
  push_cast
  linear_combination 2*E (inputA h) x*conj (E (inputA h) x) * cubic_sum h x

lemma E_cubic_first (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    E (step e₁ cubicGraph ∘ pair a b) x = 2*E b x - 8*a x*E a x := by
  have hd : AnalyticAt ℝ (step e₁ cubicGraph ∘ pair a b) x :=
    (step_analytic (cubicGraph_ana _) _).comp (ana_pair ha hb)
  have he (u : Point) : D u (step e₁ cubicGraph ∘ pair a b) x =
      2*D u b x - 8*a x*D u a x := by
    apply (D_line u hd).unique
    rw [cubic_first]
    exact (((D_line u hb).const_mul 2).fun_sub
      (((D_line u ha).fun_pow 2).const_mul 4)).congr_deriv (by simp; ring)
  rw [E,he,he,E,E]
  push_cast
  ring

lemma E_cubic_second (ha : AnalyticAt ℝ a x) (b : Scalar) :
    E (step e₂ cubicGraph ∘ pair a b) x = 2*E a x := by
  rw [cubic_second]
  have he : (fun y => 2*y 0) ∘ pair a b =ᶠ[𝓝 x] fun z => 2*a z := EventuallyEq.rfl
  simpa using E_real_scale ha he

lemma E_cubic_ratio (c : ℝ) (ha : AnalyticAt ℂ h (Hol.proj x)) :
    E (step e₁ cubicGraph ∘ pair (inputA h) (inputB c h)) x =
    -(cubicSlope h x) * E (step e₂ cubicGraph ∘ pair (inputA h) (inputB c h)) x := by
  have h₁ : AnalyticAt ℝ (inputA h) x := mode_analytic _ _ ha
  have h₂ : AnalyticAt ℝ (inputB c h) x := mode_analytic _ _ (second_analytic c ha)
  rw [E_cubic_first h₁ h₂,E_cubic_second h₁,cubic_ratio c ha]
  linear_combination 2*E (inputA h) x*cubic_sum h x

lemma E'_neg (f : Point → ℂ) (x : Point) : E' (-f) x = -E' f x := by
  simp [E',D,fderiv_neg]
  ring

lemma persistent_root {f : Point → ℂ} (hf : AnalyticAt ℝ f x) (hz : E' f x = 0)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (he : E a =ᶠ[𝓝 x] fun y => f y*E b y) :
    E a x*E₂ b x - E b x*E₂ a x = 0 := by
  rw [← E'_E ha,← E'_E hb,E'_congr he,E'_mul hf (E_analytic hb) hz,he.eq_of_nhds]
  ring

lemma cubic_root (c : ℝ) (ha : AnalyticAt ℂ h (Hol.proj x)) :
    polynomial (inputA h) (inputB c h) cubicGraph x = 0 := by
  have h₁ : AnalyticAt ℝ (inputA h) x := mode_analytic _ _ ha
  have h₂ : AnalyticAt ℝ (inputB c h) x := mode_analytic _ _ (second_analytic c ha)
  have hu := ana_pair h₁ h₂
  exact persistent_root (cubicSlope_analytic ha).neg (by rw [E'_neg,E_cubicSlope ha,neg_zero])
    ((step_analytic (cubicGraph_ana _) e₁).comp hu) ((step_analytic (cubicGraph_ana _) e₂).comp hu)
    ((near_analytic ha).mono fun _ hy => E_cubic_ratio c hy)

end Heat.Helmholtz.Null
