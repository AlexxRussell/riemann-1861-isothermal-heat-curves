module

public import Heat.Flows.TiltLabel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}

variable {A H : Labels → Point} {W : Labels → Labels} {E : Point → Point → Prop}

open FiniteHeat Reduced
variable {T : Set Point}


namespace Tilt

variable {r : ℝ} {q : Labels}

lemma analytic (r : ℝ) (q : Labels) : AnalyticAt ℝ (change r) q := by
  have h := analyticAt_pi_iff.mp (show AnalyticAt ℝ (fun p : Labels => p) q from analyticAt_id)
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact h 0
  exact ((analyticAt_const (v := r)).mul (h 0)).add (h 1)

lemma analytic_symbol (r : ℝ) (ha : AnalyticAt ℝ A (pair a b p)) :
    AnalyticAt ℝ (symbol r A) (pair a (label r a b) p) := by
  rw [← change_pair]
  have he : AnalyticAt ℝ A (change (-r) (change r (pair a b p))) := by rwa [invert]
  exact ((gramAction 1 0 r 1).toContinuousLinearMap.analyticAt _).comp
    (he.comp (analytic (-r) _))

lemma analytic_rates (r : ℝ) (ha : AnalyticAt ℝ W (pair a b p)) :
    AnalyticAt ℝ (rates r W) (pair a (label r a b) p) := by
  rw [← change_pair]
  have he : AnalyticAt ℝ W (change (-r) (change r (pair a b p))) := by rwa [invert]
  exact (analytic r _).comp (he.comp (analytic (-r) _))

lemma left (a b : Scalar) (p : Point) :
    gradient a p = (1 : ℝ) • gradient a p + (0 : ℝ) • gradient b p := by simp

lemma right (r : ℝ) (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    gradient (label r a b) p = r • gradient a p + (1 : ℝ) • gradient b p := by
  unfold label
  simpa only [one_mul,add_zero] using
    grad_affine ha.differentiableAt hb.differentiableAt r 1 0

lemma change_gram (r : ℝ) (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    gram a (label r a b) p = gramAction 1 0 r 1 (gram a b p) :=
  gram_transform (left a b p) (right r ha hb)

lemma change_drift (r : ℝ) (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    drift a (label r a b) p = change r (drift a b p) := by
  have hl : laplacian (label r a b) p = r * laplacian a p + laplacian b p := by
    unfold label
    simpa only [one_mul,add_zero] using lap_affine ha.contDiffAt hb.contDiffAt r 1 0
  rw [drift,pair,hl]
  rfl

end Tilt
end Snapshot
end Heat.Flows
