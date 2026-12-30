module

public import Heat.Helmholtz.NullSlope

@[expose] public section

/-! A single ordinary seed determines the product and its vertical eigenvalues. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


variable {o : Point} {a b c : Scalar} {F : Labels → ℝ} {B : Set Point} {μ ν ρ : ℝ}

lemma hermitian_real (a b : Scalar) (F : Labels → ℝ) (x : Point) :
    (hermitian a b F x).re =
      Hess F (pair a b x) e₁ e₁*((D (axis 0) a x)^2 + (D (axis 1) a x)^2) +
      2*Hess F (pair a b x) e₁ e₂*(D (axis 0) a x*D (axis 0) b x + D (axis 1) a x*D (axis 1) b x) +
      Hess F (pair a b x) e₂ e₂*((D (axis 0) b x)^2 + (D (axis 1) b x)^2) := by
  simp [hermitian,E]
  ring

lemma germ_trace (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o)
    (hf : AnalyticAt ℝ F (pair a b o)) (he : ∀ᶠ x in 𝓝 o, hermitian a b F x = 0) :
    Trace (germ ha) (germ hb) (base ha hb (step_analytic (step_analytic hf e₁) e₁))
      (base ha hb (step_analytic (step_analytic hf e₂) e₁))
      (base ha hb (step_analytic (step_analytic hf e₂) e₂)) := by
  have h₂ : (2 : Frac o) = germ (show AnalyticAt ℝ (fun _ => (2:ℝ)) o from analyticAt_const) := by
    exact (map_ofNat (C o) 2).symm
  unfold Trace X Y base
  simp only [pow_two,h₂,dir_germ,germ_mul,germ_add,germ_zero]
  filter_upwards [he,(ana_pair ha hb).continuousAt.eventually hf.eventually_analyticAt] with x hx hf
  simpa only [Pi.mul_apply,Pi.add_apply,Function.comp_apply,step_second _ _ hf,pow_two] using
    (hermitian_real a b F x).symm.trans (show (hermitian a b F x).re = 0 by rw [hx]; rfl)

theorem Seed.product (h : Seed a b c F o)
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : o ∈ B)
    (ht : Triple B a b c μ ν ρ) (hr : RankCase B a b c 3)
    (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) (hd : AnalyticAt ℝ c o) :
    ∃ (α β γ : ℝ) (Q : Frac o), α^2 = μ ∧ β^2 = ν ∧ (α+β)^2 = ρ ∧
      Product (germ ha) (germ hb) (germ hd) Q α β γ := by
  have hs := slope_analytic ha hb h.nonzero
  have hp := profile_germ ha hb hd h.analytic h.graph h.invertible
  have hn := germ_polynomial ((step_analytic h.analytic e₁).comp (ana_pair ha hb))
    ((step_analytic h.analytic e₂).comp (ana_pair ha hb)) h.root
  obtain ⟨α,β,γ,hg⟩ := normal_form (triple_germ ho hx ht ha hb hd) (rank_germ ho hc hx ht hr ha hb)
    hp (germ_ratio ha hb h.nonzero hs) (germ_trace ha hb h.analytic h.null) hn (germ_extra hs h.extra)
  exact ⟨α,β,γ,_,hg⟩

end Heat.Helmholtz.Null
