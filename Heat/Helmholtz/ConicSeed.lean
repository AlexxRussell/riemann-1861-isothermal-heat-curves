module

public import Heat.Helmholtz.ConicPull

@[expose] public section

/-! A single non-umbilic moving chart suffices to determine a solution by a twelfth-order jet. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Bivariate (step step_analytic)
variable {a b c : Scalar} {p : Point} {F : Labels → ℝ} {v w : Labels}
  {μ ν σ : ℝ} {B : Set Point}

def Nonumbilic (m : Scalar) (x : Point) :=
  ∀ u v, Symbol.IsNull u v → Symbol.line u v m x = 0 → Symbol.square u v m x ≠ 0

lemma basic_orthogonal (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) :
    gradient (F ∘ pair a b) p ⬝ᵥ Helmholtz.tangent a b p = 0 := by
  rw [← D_grad _ (hf.comp (Null.ana_pair ha hb)),Symbol.d_pair ha hb hf,
    D_grad _ ha,D_grad _ hb,Helmholtz.tangent,dot_self_cross,dot_cross_self]
  ring

lemma curve_chart (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hr : regular a b p) (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b)
    (h : Symbol.Moving F v w (pair a b p)) :
    let hp := Null.ana_pair (Reg.eigen_analytic ho ht.first _ hx) (Reg.eigen_analytic ho ht.second _ hx)
    ∃ χ : germs p, Curve (input ho hx ht)
      (Null.atPoint ((step_analytic hf v).comp hp)) (Null.atPoint ((step_analytic hf w).comp hp))
      (Null.atPoint ((h.analytic hf).comp hp)) χ := by
  have ha := Reg.eigen_analytic ho ht.first _ hx
  have hb := Reg.eigen_analytic ho ht.second _ hx
  obtain ⟨χ,hχ,hz⟩ := pulled_ratio h ha hb hr hf
  refine ⟨χ,?_,slope_pull h ha hb hf,hχ,hz⟩
  obtain ⟨u,_,k,_,_,hv,hd⟩ := h.detect ha hb hf hr
  have he := (of_graph ha hb hf hg hv hd).pull ha hb (Reg.eigen_analytic ho ht.third _ hx)
  rcases h.order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl he
  exact Or.inr he

theorem moving_seed (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hd : Symbol.deviation a b p ≠ 0) (hf : AnalyticAt ℝ F (pair a b p))
    (hg : c =ᶠ[𝓝 p] F ∘ pair a b) (h : Symbol.Moving F v w (pair a b p))
    (hm : Nonumbilic (step v F ∘ pair a b) p) : Intrinsic (input ho hx ht) := by
  have ha := Reg.eigen_analytic ho ht.first _ hx
  have hb := Reg.eigen_analytic ho ht.second _ hx
  have hp := Null.ana_pair ha hb
  have hr := Symbol.deviation_ne_regular hd
  obtain ⟨χ,hχ⟩ := curve_chart ho hx ht hr hf hg h
  apply hχ.intrinsic
  · obtain ⟨x,hx',he⟩ := Symbol.visible_pair ha hb hr (step_analytic hf v)
      (h.analytic hf) h.first_ne h.varies
    have hn : x ≠ 0 := by intro hz; simp [D,hz] at he
    obtain ⟨k,_,hn,hv⟩ := Symbol.null_choice hr hx' hn
    refine ⟨ray x (k • Helmholtz.tangent a b p),isotropic_ray hn,?_,?_⟩
    · rw [tangent_at,along_zero]
      exact hv
    rw [first_ray,ell_at]
    exact Symbol.line_ne (left_ne_zero_of_mul he)
  · intro z hz hs
    obtain ⟨x,y,hn,rfl⟩ := hz.ray
    rw [tangent_at,along_zero] at hs
    rw [tangent_at,first_ray,ell_at]
    refine ⟨horizontal_ne ha hb hd hn hs,?_⟩
    unfold Symbol.line
    rw [D_grad _ ((step_analytic hf v).comp hp),D_grad _ ((step_analytic hf v).comp hp)]
    exact orthogonal_ne hn hr hs (basic_orthogonal ha hb (step_analytic hf v))
      (gradient_visible ha hb hr (step_analytic hf v) h.first_ne)
  intro z hz hs
  obtain ⟨x,y,hn,rfl⟩ := hz.ray
  rw [first_ray,ell_at] at hs
  rw [second_ray,square_at]
  exact hm x y hn hs

end Heat.Helmholtz.Conic
