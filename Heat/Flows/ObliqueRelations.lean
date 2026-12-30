module

public import Heat.Flows.ObliqueChange
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {R S T₀ : Row} {K : Data}

/-- The angular and axial equations after the axial drift has been made
independent of the axial speed. All five coefficients are univariate. -/
structure Relations where
  p : ℝ → ℝ
  t : ℝ → ℝ
  m : ℝ → ℝ
  n : ℝ → ℝ
  l : ℝ → ℝ

def Relations.smooth (J : Relations) (s : ℝ) :=
  AnalyticAt ℝ J.p s ∧ AnalyticAt ℝ J.t s ∧ AnalyticAt ℝ J.m s ∧
    AnalyticAt ℝ J.n s ∧ AnalyticAt ℝ J.l s

def Relations.laws (J : Relations) (b : Scalar) (x : Point) :=
  angularSq b x = J.p (b x) * verticalSq b x + J.t (b x) ∧
  circle b x = J.m (b x) * verticalSq b x + J.n (b x) ∧ axial b x = J.l (b x)

def Data.convert (K : Data) (H G : ℝ → ℝ) : Relations where
  p := K.p ∘ G
  t s := deriv H (G s)^2 * K.t (G s)
  m s := K.mix (G s) / deriv H (G s)
  n s := deriv H (G s) * (K.n (G s) - K.β (G s) * K.t (G s))
  l s := deriv H (G s) * K.l (G s)

lemma convert_smooth (h : K.analytic s) (ha : AnalyticAt ℝ H s) (hh : deriv H s ≠ 0)
    (hg : AnalyticAt ℝ G (H s)) (he : G (H s) = s) :
    (K.convert H G).smooth (H s) := by
  obtain ⟨hb,hl,hp,ht,hy,hn⟩ := h
  have hc : ∀ {f : ℝ → ℝ}, AnalyticAt ℝ f s → AnalyticAt ℝ (f ∘ G) (H s) :=
    fun {_} hf => (show AnalyticAt ℝ _ (G (H s)) from he.symm ▸ hf).comp hg
  exact ⟨hc hp,hc ((ha.deriv.pow 2).mul ht),hc ((hy.sub (hb.mul hp)).div ha.deriv hh),
    hc (ha.deriv.mul (hn.sub (hb.mul ht))),hc (ha.deriv.mul hl)⟩

lemma convert_laws (h : K.correct b x) (hb : AnalyticAt ℝ b x) (ha : AnalyticAt ℝ H (b x))
    (hn : deriv H (b x) ≠ 0) (hd : deriv (deriv H) (b x) + K.β (b x) * deriv H (b x) = 0)
    (he : G (H (b x)) = b x) : (K.convert H G).laws (H ∘ b) x := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [Relations.laws,angular_comp hb ha,axial_comp hb ha,circle_comp hb ha,
    vertical_comp hb ha,Data.convert,Data.mix,Function.comp_apply,he,h₁,h₂,h₃,
    eq_neg_of_add_eq_zero_left hd]
  refine ⟨by ring,?_,by ring⟩
  field_simp
  ring

end Oblique
end Circular
end Transnormal
end Heat.Flows
