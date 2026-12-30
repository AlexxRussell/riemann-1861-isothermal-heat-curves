module

public import Heat.Helmholtz.RealizeFormula

@[expose] public section

/-! Restore the analytic drift and mode equations for genuine functions from their germ identities. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

lemma drift_of (hA : AnalyticAt ℝ A o) (hB : AnalyticAt ℝ B o)
    (hC : AnalyticAt ℝ C o) {r s : ℝ}
    (he : Line.lap (Null.atPoint hC) =
      Null.const o r * Null.atPoint hA + Null.const o s * Null.atPoint hB) :
    ∀ᶠ x in 𝓝 o, laplacian C x = r*A x + s*B x := by
  rw [Cylinder.lap_at] at he
  exact (Null.eq_iff (Fiber.anaLap hC) (show AnalyticAt ℝ (fun x => r*A x+s*B x) o from
    (analyticAt_const.mul hA).add (analyticAt_const.mul hB))).mp he

lemma eigen_of (hC : AnalyticAt ℝ C o) {σ : ℝ}
    (he : Line.lap (Null.atPoint hC) = Null.const o σ * Null.atPoint hC) :
    ∀ᶠ x in 𝓝 o, laplacian C x = σ*C x := by
  rw [Cylinder.lap_at] at he
  exact (Null.eq_iff (Fiber.anaLap hC) (show AnalyticAt ℝ (fun x => σ*C x) o from
    analyticAt_const.mul hC)).mp he

lemma linear_analytic (M : Recovery.Law) (q : Labels) : AnalyticAt ℝ M.flow q := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [Recovery.Law.flow] <;> fun_prop

lemma Represents.ordinary (h : Represents φ H t) (hm : Mark t y) {P Q : Labels → Point}
    (hN : NormalizedLine A B o P Q)
    (ha : Null.atPoint hN.submersion.aa = base t false)
    (hb : Null.atPoint hN.submersion.ab = base t true) :
    Ordinary A B o P Q (H.k.law (rate y 0) (rate y 1)).flow := by
  obtain ⟨u,v⟩ := h.pair hm
  rw [←ha,←hb] at u v
  have h₁ := drift_of hN.submersion.aa hN.submersion.ab hN.submersion.aa u
  have h₂ := drift_of hN.submersion.aa hN.submersion.ab hN.submersion.ab v
  refine ⟨hN,linear_analytic _ _,?_⟩
  filter_upwards [h₁,h₂] with x hu hv
  funext i
  fin_cases i
  · exact hu
  exact hv

end Realize

end Heat.Helmholtz.Rational
