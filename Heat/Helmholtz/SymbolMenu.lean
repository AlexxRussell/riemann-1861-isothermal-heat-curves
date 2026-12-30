module

public import Heat.Helmholtz.SymbolChain

@[expose] public section

/-! A common three-direction test for two nonzero covectors on the label plane. -/

noncomputable section
namespace Heat.Helmholtz.Symbol
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Bivariate (step step_analytic step_second)


variable {x : Point} {a b c : Scalar} {F G : Labels → ℝ}

def Detected (a b : Scalar) (F : Labels → ℝ) (x : Point) : Prop :=
  ∃ u ∈ menu a b x, ∃ k : ℝ, k ≠ 0 ∧ IsNull u (k • tangent a b x) ∧
    offHorizontal a b x u (k • tangent a b x) ∧ pF u (k • tangent a b x) a b F x ≠ 0

lemma tangent_zero (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (k : ℝ) :
    D (k • tangent a b x) a x = 0 ∧ D (k • tangent a b x) b x = 0 := by
  simp [D_grad _ ha,D_grad _ hb,tangent,dotProduct_smul,dot_self_cross,dot_cross_self]

theorem detect_invertible (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hf : AnalyticAt ℝ F (pair a b x)) (hh : Null.detH F (pair a b x) ≠ 0)
    (hn : deviation a b x ≠ 0) : Detected a b F x := by
  obtain ⟨u,hu,k,hk,hv,hw,he⟩ := detecting_direction ha hb hn
  obtain ⟨hz,hz'⟩ := tangent_zero ha hb k
  refine ⟨u,hu,k,hk,hv,hw,?_⟩
  intro h
  have h₀ := pF_im ha hb hf hz hz' u
  rw [h,Complex.zero_im] at h₀
  exact mul_ne_zero (mul_ne_zero (by norm_num) hh) he h₀.symm

lemma visible (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hr : regular a b x) (hf : AnalyticAt ℝ F (pair a b x)) (hn : fderiv ℝ F (pair a b x) ≠ 0) :
    D (gradient a x) (F ∘ pair a b) x ≠ 0 ∨ D (gradient b x) (F ∘ pair a b) x ≠ 0 := by
  by_contra! hz
  obtain ⟨h₁,h₂⟩ := hz
  rw [d_pair ha hb hf,D_grad _ ha,D_grad _ hb,dotProduct_comm (gradient b x)] at h₁
  rw [d_pair ha hb hf,D_grad _ ha,D_grad _ hb] at h₂
  have hd : (gradient a x ⬝ᵥ gradient a x)*(gradient b x ⬝ᵥ gradient b x) -
      (gradient a x ⬝ᵥ gradient b x)^2 ≠ 0 := by
    have hh := dot_ne hr
    rwa [cross_dot_cross,dotProduct_comm (gradient b x) (gradient a x),← pow_two] at hh
  have h₀ : step e₁ F (pair a b x) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination (gradient b x ⬝ᵥ gradient b x)*h₁ - (gradient a x ⬝ᵥ gradient b x)*h₂
  have h₃ : step e₂ F (pair a b x) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination (gradient a x ⬝ᵥ gradient a x)*h₂ - (gradient a x ⬝ᵥ gradient b x)*h₁
  unfold step at h₀ h₃
  apply hn
  apply ContinuousLinearMap.ext
  intro u
  rw [labels_decomp u,map_add,map_smul,map_smul,h₀,h₃,smul_zero,smul_zero,add_zero]
  rfl

lemma two_directions {A B X Y : ℝ} (h : A ≠ 0 ∨ B ≠ 0) (k : X ≠ 0 ∨ Y ≠ 0) :
    A*X ≠ 0 ∨ B*Y ≠ 0 ∨ (A+B)*(X+Y) ≠ 0 := by
  by_contra! he
  obtain ⟨h₁,h₂,h₃⟩ := he
  rcases h with h|h
  · have hx := (mul_eq_zero.mp h₁).resolve_left h
    have hy := k.resolve_left (not_ne_iff.mpr hx)
    have hb := (mul_eq_zero.mp h₂).resolve_right hy
    rw [hx,hb,add_zero,zero_add] at h₃
    exact mul_ne_zero h hy h₃
  have hy := (mul_eq_zero.mp h₂).resolve_left h
  have hx := k.resolve_right (not_ne_iff.mpr hy)
  have ha := (mul_eq_zero.mp h₁).resolve_right hx
  rw [hy,ha,zero_add,add_zero] at h₃
  exact mul_ne_zero h hx h₃

lemma visible_pair (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hr : regular a b x)
    (hf : AnalyticAt ℝ F (pair a b x)) (hg : AnalyticAt ℝ G (pair a b x))
    (hn : fderiv ℝ F (pair a b x) ≠ 0) (hm : fderiv ℝ G (pair a b x) ≠ 0) :
    ∃ u ∈ menu a b x, D u (F ∘ pair a b) x * D u (G ∘ pair a b) x ≠ 0 := by
  rcases two_directions (visible ha hb hr hf hn) (visible ha hb hr hg hm) with h|h|h
  · exact ⟨gradient a x,by simp [menu],h⟩
  · exact ⟨gradient b x,by simp [menu],h⟩
  exact ⟨gradient a x+gradient b x,by simp [menu],by rwa [D_vec_add,D_vec_add]⟩

end Heat.Helmholtz.Symbol
