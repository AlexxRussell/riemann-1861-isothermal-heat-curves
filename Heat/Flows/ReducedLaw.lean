module

public import Heat.Flows.ReducedNearby
public import Heat.Flows.LineChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

structure Law where
  a : Labels → ℝ
  b : Labels → ℝ
  c : Labels → ℝ
  d : Labels → ℝ

structure Analytic (L : Law) (p : Labels) : Prop where
  a : AnalyticAt ℝ L.a p
  b : AnalyticAt ℝ L.b p
  c : AnalyticAt ℝ L.c p
  d : AnalyticAt ℝ L.d p

variable {L M : Law}

def atGerm (F : Labels → ℝ) (q : Labels) : germs q := by
  classical
  exact if h : AnalyticAt ℝ F q then Bivariate.atPoint h else 0

lemma germ_eq (h : AnalyticAt ℝ F p) : atGerm F p = Bivariate.atPoint h := by
  simp only [atGerm,dite_eq_left h]

lemma germ_coherent (h : AnalyticAt ℝ F p) : Coherent p (atGerm F) := by
  refine ⟨F,?_⟩
  filter_upwards [h.eventually_analyticAt] with q hq
  exact ⟨hq,(germ_eq hq).symm⟩

def Law.coeff (L : Law) (q : Labels) : Coeff q :=
  ⟨atGerm L.a q,atGerm L.b q,atGerm L.c q,atGerm L.d q⟩

lemma Analytic.smooth (h : Analytic L p) : Smooth p L.coeff :=
  ⟨germ_coherent h.a,germ_coherent h.b,germ_coherent h.c,germ_coherent h.d⟩

lemma Analytic.near (h : Analytic L p) : ∀ᶠ q in 𝓝 p, Analytic L q := by
  filter_upwards [h.a.eventually_analyticAt,h.b.eventually_analyticAt,
    h.c.eventually_analyticAt,h.d.eventually_analyticAt] with q ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

def Law.eval (L : Law) (F : Labels → ℝ) (p : Labels) :=
  L.a p*step e₁ (step e₁ F) p + L.b p*step e₁ (step e₂ F) p +
    L.c p*step e₁ F p + L.d p*step e₂ F p

lemma Analytic.law (h : Analytic L p) (hf : AnalyticAt ℝ F p)
    (hg : AnalyticAt ℝ G p) (he : G =ᶠ[𝓝 p] L.eval F) :
    Bivariate.atPoint hg = (L.coeff p).op (Bivariate.atPoint hf) := by
  rw [Law.coeff,Coeff.op,germ_eq h.a,germ_eq h.b,germ_eq h.c,germ_eq h.d]
  exact Subtype.ext (Germ.coe_eq.mpr he)

lemma Analytic.transverse (h : Analytic L p) (hf : AnalyticAt ℝ F p)
    (he : ∀ᶠ q in 𝓝 p, L.eval F q + step e₂ (step e₂ F) q = 0) :
    (L.coeff p).transverse (Bivariate.atPoint hf) = 0 := by
  rw [Law.coeff,Coeff.transverse,Coeff.op,germ_eq h.a,germ_eq h.b,germ_eq h.c,germ_eq h.d]
  exact Subtype.ext (Germ.coe_eq.mpr (show
    (fun q => L.eval F q + step e₂ (step e₂ F) q) =ᶠ[𝓝 p] fun _ => 0 from he))

end Reduced
end Heat.Flows
