module

public import Heat.Helmholtz.SymbolMoving

@[expose] public section

/-! A finite menu detects every invertible or moving Hessian at ordinary points of a rank-three triple. -/

noncomputable section
namespace Heat.Helmholtz.Symbol
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Bivariate (step step_analytic step_second)


variable {x : Point} {a b c : Scalar} {F : Labels → ℝ} {v w : Labels}
  {B : Set Point} {μ ν ρ : ℝ}

lemma line_ne {f : Scalar} {u t : Point} (h : D u f x ≠ 0) : line u t f x ≠ 0 := by
  intro he
  exact h (by simpa [line] using congrArg Complex.re he)

theorem Moving.detect (h : Moving F v w (pair a b x))
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hf : AnalyticAt ℝ F (pair a b x))
    (hr : regular a b x) : Detected a b F x := by
  obtain ⟨u,hu,he⟩ := visible_pair ha hb hr (step_analytic hf v) (h.analytic hf) h.first_ne h.varies
  have hn : u ≠ 0 := by
    intro hz
    simp [D,hz] at he
  obtain ⟨k,hk,hv,hw⟩ := null_choice hr hu hn
  have h₁ : determinant u (k • tangent a b x) (step v F ∘ pair a b) (step w F ∘ pair a b) x ≠ 0 := by
    rw [h.factor ha hb hf]
    exact mul_ne_zero (line_ne (right_ne_zero_of_mul he)) (pow_ne_zero 2 (line_ne (left_ne_zero_of_mul he)))
  refine ⟨u,hu,k,hk,hv,hw,?_⟩
  rcases h.order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h₁
  intro he
  exact h₁ (sub_eq_zero.mpr (sub_eq_zero.mp he).symm)

def Changing (F : Labels → ℝ) (y : Labels) : Prop :=
  Null.detH F y ≠ 0 ∨ Moving F e₁ e₂ y ∨ Moving F e₂ e₁ y

theorem generic_detection (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ ν ρ) (hr : RankCase B a b c 3) :
    Generic B (fun x => ∀ F, AnalyticAt ℝ F (pair a b x) → Changing F (pair a b x) →
      Detected a b F x) := by
  apply (deviation_nonzero ho hc ht hr).imp
  intro x hx hn F hf hh
  have ha := Reg.eigen_analytic ho ht.first x hx
  have hb := Reg.eigen_analytic ho ht.second x hx
  rcases hh with hh|hh|hh
  · exact detect_invertible ha hb hf hh hn
  · exact hh.detect ha hb hf (deviation_ne_regular hn)
  exact hh.detect ha hb hf (deviation_ne_regular hn)

end Heat.Helmholtz.Symbol
