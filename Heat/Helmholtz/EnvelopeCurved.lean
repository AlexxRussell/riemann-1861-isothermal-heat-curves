module

public import Heat.Helmholtz.EnvelopeRule

@[expose] public section

/-! Analytic curved envelopes in the slope coordinate.  The three scalar
functions encode the tangent planes of the profile. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}


open Bivariate

def intercept (F : Labels → ℝ) (q : Labels) :=
  F q - (q 0 * step e₁ F q + q 1 * step e₂ F q)

def support (T : Labels → ℝ) (q : Labels) := q 0 + T q*q 1

lemma coord (p : Labels) (i : Fin 2) : AnalyticAt ℝ (fun q : Labels => q i) p :=
  (ContinuousLinearMap.proj i : Labels →L[ℝ] ℝ).analyticAt p

lemma intercept_ana (hf : AnalyticAt ℝ F p) : AnalyticAt ℝ (intercept F) p :=
  hf.sub (((coord p 0).mul (step_analytic hf e₁)).add
    ((coord p 1).mul (step_analytic hf e₂)))

lemma support_ana (ht : AnalyticAt ℝ T p) : AnalyticAt ℝ (support T) p :=
  (coord p 0).add (ht.mul (coord p 1))

structure SupportLaw (T : Labels → ℝ) (p : Labels) (P : ℝ → ℝ) : Prop where
  ana : AnalyticAt ℝ P (T p)
  eqn : support T =ᶠ[𝓝 p] P ∘ T

structure Family (P A B C : ℝ → ℝ) (t : ℝ) : Prop where
  first : AnalyticAt ℝ A t
  second : AnalyticAt ℝ B t
  third : AnalyticAt ℝ C t
  slope : ∀ᶠ u in 𝓝 t, deriv B u = u * deriv A u
  height : ∀ᶠ u in 𝓝 t, deriv C u = -(P u * deriv A u)

def evaluate (T : Labels → ℝ) (A B C : ℝ → ℝ) (q : Labels) :=
  q 0 * A (T q) + q 1 * B (T q) + C (T q)

def Curved (T : Labels → ℝ) (P : ℝ → ℝ) (F : Labels → ℝ) (p : Labels) : Prop :=
  ∃ A B C, Family P A B C (T p) ∧ F =ᶠ[𝓝 p] evaluate T A B C

variable {P : ℝ → ℝ}

lemma support_exists (ht : Parameter T p) (hr : Ruling (Bivariate.atPoint ht.ana)) :
    ∃ P, SupportLaw T p P := by
  obtain ⟨P,hP,he⟩ := ht.constant_along hr (support_ana ht.ana) hr.line
  exact ⟨P,hP,he⟩

theorem curved (ht : Parameter T p) (hr : Ruling (Bivariate.atPoint ht.ana))
    (hp : SupportLaw T p P)
    (hf : AnalyticAt ℝ F p) (h : Ruled (Bivariate.atPoint ht.ana) (Bivariate.atPoint hf)) :
    Curved T P F p := by
  obtain ⟨A,hA,eA⟩ := ht.constant_along hr (step_analytic hf e₁) h.first
  obtain ⟨B,hB,eB⟩ := ht.constant_along hr (step_analytic hf e₂) h.yy
  obtain ⟨C,hC,eC⟩ := ht.constant_along hr (intercept_ana hf) h.intercept
  have dA := ht.derivative hA eA
  have hn := (step_analytic ht.ana e₁).continuousAt.eventually_ne ht.reg
  refine ⟨A,B,C,⟨hA,hB,hC,?_,?_⟩,?_⟩
  · apply ht.recover
    have hh : ∀ᶠ q in 𝓝 p, step e₁ (step e₂ F) q = T q * step e₁ (step e₁ F) q :=
      Germ.coe_eq.mp (congrArg Subtype.val h.xy)
    filter_upwards [hn,dA,ht.derivative hB eB,hh] with q hq ha hb he
    exact mul_right_cancel₀ hq (by rw [← hb,mul_assoc,← ha,he])
  · apply ht.recover
    have hh : ∀ᶠ q in 𝓝 p, step e₁ (intercept F) q =
        -(support T q * step e₁ (step e₁ F) q) :=
      Germ.coe_eq.mp (congrArg Subtype.val h.moment_x)
    filter_upwards [hn,dA,ht.derivative hC eC,hh,hp.eqn] with q hq ha hc he he'
    exact mul_right_cancel₀ hq (by rw [← hc,neg_mul,mul_assoc,← ha,he,he']; rfl)
  filter_upwards [eA,eB,eC] with q ha hb hc
  rw [intercept,ha,hb] at hc
  exact sub_eq_iff_eq_add'.mp hc

end Envelope

end Heat.Helmholtz.Fiber
