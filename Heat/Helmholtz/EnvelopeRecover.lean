module

public import Heat.Helmholtz.EnvelopeCurved

@[expose] public section

/-! Converses for the curved and parallel envelope formulas. The first
derivative of the family cancels by the equation of the support line. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}


open Bivariate

variable {P A B C : ℝ → ℝ}

def substitution (ht : AnalyticAt ℝ T p) (ha : AnalyticAt ℝ A (T p)) : germs p :=
  Bivariate.atPoint (ha.comp ht)

lemma chain (ht : AnalyticAt ℝ T p) (ha : AnalyticAt ℝ A (T p)) (v : Labels) :
    diff v (substitution ht ha) = substitution ht ha.deriv * diff v (Bivariate.atPoint ht) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [ht.eventually_analyticAt,ht.continuousAt.eventually ha.eventually_analyticAt]
    with q hq hq'
  change fderiv ℝ (A ∘ T) q v = deriv A (T q) * fderiv ℝ T q v
  rw [(hq'.differentiableAt.hasDerivAt.comp_hasFDerivAt q hq.differentiableAt.hasFDerivAt).fderiv]
  rfl

lemma Family.cancel (ht : AnalyticAt ℝ T p) (hp : SupportLaw T p P)
    (h : Family P A B C (T p)) :
    label p 0 * substitution ht h.first.deriv + label p 1 * substitution ht h.second.deriv +
      substitution ht h.third.deriv = 0 := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [hp.eqn,ht.continuousAt.eventually h.slope,
    ht.continuousAt.eventually h.height] with q he hs hh
  change q 0 * deriv A (T q) + q 1 * deriv B (T q) + deriv C (T q) = 0
  change q 0 + T q*q 1 = P (T q) at he
  rw [hs,hh,← he]
  ring

lemma Family.linear (ht : AnalyticAt ℝ T p) (hp : SupportLaw T p P)
    (h : Family P A B C (T p)) (v : Labels) :
    diff v (label p 0 * substitution ht h.first + label p 1 * substitution ht h.second +
      substitution ht h.third) =
      diff v (label p 0) * substitution ht h.first + diff v (label p 1) * substitution ht h.second := by
  simp only [diff_add,diff_mul,chain]
  linear_combination diff v (Bivariate.atPoint ht) * h.cancel ht hp

theorem Curved.ruled (ht : Parameter T p) (hr : Ruling (Bivariate.atPoint ht.ana))
    (hp : SupportLaw T p P) (hf : AnalyticAt ℝ F p) (h : Curved T P F p) :
    Ruled (Bivariate.atPoint ht.ana) (Bivariate.atPoint hf) := by
  obtain ⟨A,B,C,h,hF⟩ := h
  have he : Bivariate.atPoint hf =
      label p 0 * substitution ht.ana h.first + label p 1 * substitution ht.ana h.second +
        substitution ht.ana h.third := Subtype.ext hF.germ_eq
  have hx : X (Bivariate.atPoint hf) = substitution ht.ana h.first := by
    rw [X,he,h.linear ht.ana hp]
    simp
  have hy : Y (Bivariate.atPoint hf) = substitution ht.ana h.second := by
    rw [Y,he,h.linear ht.ana hp]
    simp
  have hs : substitution ht.ana h.second.deriv =
      Bivariate.atPoint ht.ana * substitution ht.ana h.first.deriv :=
    Subtype.ext (Germ.coe_eq.mpr (ht.ana.continuousAt.eventually h.slope))
  constructor
  · rw [hy,hx,X,X,chain,chain,hs,mul_assoc]
  rw [hy,Y,X,chain,chain]
  unfold Ruling at hr
  linear_combination substitution ht.ana h.second.deriv * hr

theorem curved_iff (ht : Parameter T p) (hr : Ruling (Bivariate.atPoint ht.ana))
    (hp : SupportLaw T p P) (hf : AnalyticAt ℝ F p) :
    Ruled (Bivariate.atPoint ht.ana) (Bivariate.atPoint hf) ↔ Curved T P F p :=
  ⟨curved ht hr hp hf,Curved.ruled ht hr hp hf⟩

end Envelope

end Heat.Helmholtz.Fiber
