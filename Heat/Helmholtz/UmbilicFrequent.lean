module

public import Heat.Helmholtz.UmbilicPatch
public import Heat.Helmholtz.FixedNormal

@[expose] public section

/-! Non-umbilic points occur arbitrarily close to each ordinary moving chart. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


open Bivariate (step step_analytic)
variable {a b c : Scalar} {p : Point} {F : Labels → ℝ} {v w : Labels}
  {μ ν σ : ℝ} {B : Set Point}

lemma swapped (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hw : wedge a b p ≠ 0) :
    wedge b a p ≠ 0 := by
  rw [Fiber.Singular.wedge_swap ha hb]
  intro he
  apply hw
  funext i
  have h₀ := congrFun he 2
  have h₁ := congrFun he 1
  have h₂ := congrFun he 0
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem frequent (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hr : regular a b p) (hw : wedge a b p ≠ 0) (hf : AnalyticAt ℝ F (pair a b p))
    (hg : c =ᶠ[𝓝 p] F ∘ pair a b) (h : Symbol.Moving F v w (pair a b p)) :
    ∃ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, Conic.Nonumbilic (step v F ∘ pair a b) y := by
  have ha := Reg.eigen_analytic ho ht.first _ hx
  have hb := Reg.eigen_analytic ho ht.second _ hx
  have hc := Reg.eigen_analytic ho ht.third _ hx
  have hp := Null.ana_pair ha hb
  have hm := (step_analytic hf v).comp hp
  have hn := Conic.gradient_visible ha hb hr (step_analytic hf v) h.first_ne
  have h₁ := Line.data_of ht.first ho hx ha
  have h₂ := Line.data_of ht.second ho hx hb
  have h₃ := Line.data_of ht.third ho hx hc
  obtain ⟨χ,hρ,hχ⟩ := Conic.pulled_ratio h ha hb hr hf
  obtain ⟨u,_,k,_,_,hv,hd⟩ := h.detect ha hb hf hr
  have he := (Line.of_graph ha hb hf hg hv hd).pull ha hb hc
  have hl := Conic.slope_pull h ha hb hf
  rcases h.order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨r,hr',hr''⟩ := label_relation (A := Null.atPoint ha) (B := Null.atPoint hb)
      h ha hb hf (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
    exact no_patch ha hb hm hr hw hn h₁ h₂ h₃ he hl hρ hχ hr' hr''
  obtain ⟨r,hr',hr''⟩ := label_relation (A := Null.atPoint hb) (B := Null.atPoint ha)
    h ha hb hf (Or.inr ⟨rfl,rfl,rfl,rfl⟩)
  rw [add_comm] at he
  exact no_patch hb ha hm (regular_swap hr) (swapped ha hb hw) hn h₂ h₁ h₃ he hl hρ hχ hr' hr''

end Heat.Helmholtz.Umbilic
