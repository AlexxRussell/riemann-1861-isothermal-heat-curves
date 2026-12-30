module

public import Heat.Helmholtz.NullLift

@[expose] public section

/-! Global product representation for the constant-line, invertible-Hessian branch. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {a b c f g : Scalar} {B : Set Point} {μ ν ρ α β γ d : ℝ}
    {F : Labels → ℝ} {h : ℂ → ℂ}

lemma Horizontal.combine (h : Horizontal B f g d)
    (ho : IsOpen B) (hs : ConnectedSlices B) (hf : AnalyticOnNhd ℝ f B) (hg : AnalyticOnNhd ℝ g B) :
    ∃ l : ℂ → ℂ, ∀ x ∈ B, AnalyticAt ℂ l (Hol.proj x) ∧
      l (Hol.proj x) = Null.combine f g d x := by
  have ha : AnalyticOnNhd ℝ (Null.combine f g d) B :=
    fun _ hx => analytic_combine (hf _ hx) (hg _ hx) h.nonzero
  have hz (x : Point) (hx : x ∈ B) : D (axis 2) (Null.combine f g d) x = 0 := by
    obtain ⟨h₁,h₂⟩ := D_combine (hf _ hx) (hg _ hx) h.nonzero (axis 2)
    apply Complex.ext
    · exact h₁.trans (h.left x hx)
    rw [h₂,show D (axis 2) g x = 0 from h.right x hx,zero_div]
    rfl
  have hcr := fun x hx => h.cr hx (hf x hx) (hg x hx)
  exact ⟨_,fun _ hx => ⟨descend_analytic ho hs ha hz hcr hx,descend_eq ho hs ha hz hx⟩⟩

structure Form (B : Set Point) (a b c : Scalar) (α β d γ : ℝ) (l : ℂ → ℂ) : Prop where
  distinct : Distinct α β
  scale : d ≠ 0
  factor : γ ≠ 0
  analytic : ∀ x ∈ B, AnalyticAt ℂ l (Hol.proj x)
  regular : ∀ x ∈ B, deriv l (Hol.proj x) ≠ 0
  first : ∀ x ∈ B, a x = firstMode α l x
  second : ∀ x ∈ B, b x = d*secondMode β l x
  third : ∀ x ∈ B, c x = γ*a x*b x

lemma unstrip (a : Scalar) (α : ℝ) (x : Point) :
    Real.exp (α*x 2) * strip α a x = a x := by
  rw [strip,weight,← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul]

lemma grad_scaled (ha : DifferentiableAt ℝ a x) (d : ℝ) :
    gradient (fun z => d*a z) x = d • gradient a x :=
  funext fun i => ((partial_at' ha i).const_mul d).deriv

lemma regular_product (hp : planeRank a b c x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (he : c =ᶠ[𝓝 x] fun z => γ*a z*b z) : regular a b x := by
  have hh : gradient c x = (γ*b x) • gradient a x + (γ*a x) • gradient b x := by
    have he' : c =ᶠ[𝓝 x] fun z => γ*(a z*b z) :=
      he.mono fun z hz => hz.trans (mul_assoc ..)
    rw [grad_congr he',grad_scaled (a := fun z => a z*b z) (ha.mul hb),product_gradient ha hb,smul_add,smul_smul,smul_smul]
  exact regular_of_dependence hp hh

lemma regular_deriv (ha : AnalyticAt ℂ h (Hol.proj x)) (hr : regular a b x)
    (he : a =ᶠ[𝓝 x] firstMode α h) (hf : b =ᶠ[𝓝 x] fun z => d*secondMode β h z) :
    deriv h (Hol.proj x) ≠ 0 := by
  intro hz
  apply hr
  rw [grad_congr he,grad_congr hf,grad_scaled (mode_analytic _ _ ha).differentiableAt,
    mode_grad _ _ ha,mode_grad _ _ ha]
  ext i
  fin_cases i <;> simp [mode,hz,cross_apply]

theorem Separated.form (h : Separated B a b c α β d γ)
    (ho : IsOpen B) (hs : ConnectedSlices B) (hd : Distinct α β)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (hp : ∀ x ∈ B, planeRank a b c x) : ∃ l, Form B a b c α β d γ l := by
  obtain ⟨l,hl⟩ := h.horizontal.combine ho hs
    (fun _ hy => strip_analytic α (ha _ hy)) (fun _ hy => strip_analytic β (hb _ hy))
  have h₁ (x : Point) (hx : x ∈ B) : a x = firstMode α l x := by
    simp only [firstMode,mode,(hl x hx).2,reCLM_apply,combine_re,unstrip]
  have h₂ (x : Point) (hx : x ∈ B) : b x = d*secondMode β l x := by
    simp only [secondMode,mode,(hl x hx).2,imCLM_apply,combine_im,← mul_div_assoc,unstrip]
    rw [mul_div_assoc]
    exact (mul_div_cancel₀ (b x) h.horizontal.nonzero).symm
  refine ⟨l,hd,h.horizontal.nonzero,h.nonzero,fun _ hx => (hl _ hx).1,?_,h₁,h₂,h.product⟩
  intro x hx
  have hr := regular_product (γ := γ) (hp _ hx) (ha _ hx).differentiableAt
    (hb _ hx).differentiableAt ((ho.eventually_mem hx).mono h.product)
  exact regular_deriv (α := α) (β := β) (d := d) (hl _ hx).1 hr
    ((ho.eventually_mem hx).mono h₁) ((ho.eventually_mem hx).mono h₂)

theorem classify (ho : IsOpen B) (hc : IsPreconnected B) (hs : ConnectedSlices B)
    (ht : Triple B a b c μ ν ρ) (hr : RankCase B a b c 3) (hx : x ∈ B) (h : Seed a b c F x) :
    ∃ α β d γ l, α^2 = μ ∧ β^2 = ν ∧ (α+β)^2 = ρ ∧ Form B a b c α β d γ l := by
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have hd := Reg.eigen_analytic ho ht.third
  obtain ⟨α,β,γ,_,hα,hβ,hs',he⟩ := h.product ho hc hx ht hr (ha _ hx) (hb _ hx) (hd _ hx)
  obtain ⟨d,hf⟩ := he.separate hc hx ha hb hd
  have hv : Distinct α β := by unfold Distinct; rw [hα,hβ,hs']; exact ht.distinct
  obtain ⟨l,hl⟩ := hf.form ho hs hv ha hb ht.rank
  exact ⟨α,β,d,γ,l,hα,hβ,hs',hl⟩

end Heat.Helmholtz.Null
