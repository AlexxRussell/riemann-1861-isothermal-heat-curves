module

public import Heat.Helmholtz.EnvelopeLift
public import Heat.Helmholtz.BasicDescent
public import Heat.Flows.BivariateHessian

@[expose] public section

/-! Analytic factorization through one regular scalar on the label plane. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}


open Bivariate

def zeroLine (t : ℝ) : Labels := ![t,0]

lemma line_ana (t : ℝ) : AnalyticAt ℝ zeroLine t := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_id
  exact contDiffAt_const

structure Parameter (T : Labels → ℝ) (p : Labels) : Prop where
  ana : AnalyticAt ℝ T p
  reg : step e₁ T p ≠ 0

namespace Parameter

lemma lifted (ht : Parameter T p) :
    Submersion (T ∘ xy) z (Flows.join p 0) := by
  have h : AnalyticAt ℝ T (xy (Flows.join p 0)) := by simpa using ht.ana
  exact ⟨h.comp (xy.analyticAt _),z.analyticAt _,submersion h (by
    rw [xy_join]
    exact ht.reg)⟩

lemma base (T : Labels → ℝ) (p : Labels) :
    pair (T ∘ xy) z (Flows.join p 0) = zeroLine (T p) := by
  simp [pair,zeroLine]

lemma recover (ht : Parameter T p) {P : ℝ → Prop}
    (h : ∀ᶠ q in 𝓝 p, P (T q)) : ∀ᶠ t in 𝓝 (T p), P t := by
  have hh : ∀ᶠ x in 𝓝 (Flows.join p 0), P (T (xy x)) := by
    apply (xy.continuous.continuousAt.eventually (show ∀ᶠ q in 𝓝 (xy (Flows.join p 0)), P (T q) by
      simpa using h))
  have he := ht.lifted.recover (P:=fun y => P (y 0)) hh
  rw [base] at he
  exact (line_ana (T p)).continuousAt.eventually he

theorem factor (ht : Parameter T p) (hf : AnalyticAt ℝ F p)
    (he : X (Bivariate.atPoint hf) * Y (Bivariate.atPoint ht.ana) =
      Y (Bivariate.atPoint hf) * X (Bivariate.atPoint ht.ana)) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f (T p) ∧ F =ᶠ[𝓝 p] f ∘ T := by
  have h : ∀ᶠ q in 𝓝 p, step e₁ F q * step e₂ T q = step e₂ F q * step e₁ T q :=
    Germ.coe_eq.mp (congrArg Subtype.val he)
  have he' : Basic (tangent (T ∘ xy) z) (Flows.join p 0) (F ∘ xy) := by
    have ha : AnalyticAt ℝ F (xy (Flows.join p 0)) := by simpa using hf
    have hh : Tendsto xy (𝓝 (Flows.join p 0)) (𝓝 p) := by
      simpa using (xy.continuous.continuousAt (x:=Flows.join p 0)).tendsto
    refine ⟨ha.comp (xy.analyticAt _),?_⟩
    filter_upwards [hh.eventually ht.ana.eventually_analyticAt,hh.eventually hf.eventually_analyticAt,
      hh.eventually h] with x hx hx' hx''
    exact flat hx hx' hx''
  obtain ⟨G,hG,hg⟩ := ht.lifted.factor he'
  rw [base] at hG
  refine ⟨G ∘ zeroLine,hG.comp (line_ana _),?_⟩
  filter_upwards [(embedded (p:=p) 0).continuousAt.eventually hg] with q hq
  change F (xy (Flows.join q 0)) = G (pair (T ∘ xy) z (Flows.join q 0)) at hq
  rw [xy_join,base] at hq
  exact hq

lemma constant_along (ht : Parameter T p) {m : germs p}
    (hT : Y (Bivariate.atPoint ht.ana) = m * X (Bivariate.atPoint ht.ana))
    (hf : AnalyticAt ℝ F p) (hF : Y (Bivariate.atPoint hf) = m * X (Bivariate.atPoint hf)) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f (T p) ∧ F =ᶠ[𝓝 p] f ∘ T := by
  apply ht.factor hf
  rw [hT,hF]
  ring

lemma derivative (ht : Parameter T p) {f : ℝ → ℝ}
    (ha : AnalyticAt ℝ f (T p)) (he : F =ᶠ[𝓝 p] f ∘ T) :
    ∀ᶠ q in 𝓝 p, step e₁ F q = deriv f (T q) * step e₁ T q := by
  filter_upwards [ht.ana.eventually_analyticAt,ht.ana.continuousAt.eventually ha.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with q hq hq' hq''
  have hl := hq'.differentiableAt.hasDerivAt.comp_hasFDerivAt q hq.differentiableAt.hasFDerivAt
  rw [step,EventuallyEq.fderiv_eq hq'',hl.fderiv]
  rfl

end Parameter

end Envelope

end Heat.Helmholtz.Fiber
