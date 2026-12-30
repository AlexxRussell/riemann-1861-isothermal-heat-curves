module

public import Heat.Helmholtz.JetSymbols

@[expose] public section

/-! Analytic scalar chart solutions supply the germ equations without formal series hypotheses. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


def Solution (s : Spec) (r : Scalar) (G : ℝ → ℝ) (p : Point) :=
  ∀ᶠ x in 𝓝 p, s.ScalarSystem r G x

def profile : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, G => G
  | j+1, G => deriv (profile j G)

lemma analytic_profile {x : ℝ} (h : AnalyticAt ℝ G x) (j : ℕ) :
    AnalyticAt ℝ (profile j G) x := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.deriv

namespace Solution
variable (h : Solution s r G p)

include h in
lemma data : Data s r G p := h.self_of_nhds.1

def sequence (j : ℕ) := Null.atPoint ((analytic_profile h.data.profile j).comp h.data.label)

lemma chain (j : ℕ) (u : Point) :
    diff u (h.sequence j) = h.sequence (j+1) * diff u (Null.atPoint h.data.label) := by
  have ha := analytic_profile h.data.profile j
  have hr := h.data.label
  apply (eq_iff (anaD (ha.comp hr) u) ((ha.deriv.comp hr).mul (anaD hr u))).mpr
  filter_upwards [hr.eventually_analyticAt,hr.continuousAt.eventually ha.eventually_analyticAt]
    with y hy hg
  simp only [Pi.mul_apply,Function.comp_apply,D_grad u (hg.comp hy),
    Weighted.grad_scalar hy.differentiableAt hg.differentiableAt,smul_dotProduct,smul_eq_mul,
    D_grad u hy]

lemma drift :
    Line.lap (Null.atPoint h.data.label) =
      const p s.μ * Null.atPoint h.data.label + const p s.η * Null.atPoint h.data.mode := by
  let A (i : Fin 3) := anaD (anaD h.data.label (axis i)) (axis i)
  apply (eq_iff (((A 0).add (A 1)).add (A 2))
    (show AnalyticAt ℝ (fun y => s.μ*r y+s.η*s.mode G r y) p from
      (analyticAt_const.mul h.data.label).add (analyticAt_const.mul h.data.mode))).mpr
  filter_upwards [h] with z hz
  simpa only [Pi.add_apply,Null.D_axis₂ hz.1.label] using (lap_trace hz.1.label).symm.trans hz.2.2.1

lemma wave : Line.lap (Null.atPoint h.data.mode) = const p s.ν * Null.atPoint h.data.mode := by
  apply eigen_of h.data.mode
  filter_upwards [h,eventually_eventually_nhds.mpr h] with z hz hn
  exact (hz.1.balance_iff (hn.mono fun _ hy => hy.2.2.1)).mp hz.2.2.2

lemma kinetic_at :
    kinetic (Null.atPoint h.data.label) = Null.atPoint (anaDot (anaGrad h.data.label) (anaGrad h.data.label)) := by
  rw [kinetic,grad_at,←dot_pack (anaGrad h.data.label) (anaGrad h.data.label)]
  simp only [dotProduct,pow_two]

lemma energy :
    h.sequence 2 * kinetic (Null.atPoint h.data.label) =
      const p s.σ * h.sequence 0 - const p s.μ * Null.atPoint h.data.label * h.sequence 1 +
      pressure s h.sequence * Null.atPoint h.data.mode := by
  rw [h.kinetic_at]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [h] with y hy
  exact hy.1.energy

lemma invertible : evaluate p (pressure s h.sequence) ≠ 0 := h.data.ordinary.2

lemma regular : evaluate p (kinetic (Null.atPoint h.data.label)) ≠ 0 := by
  rw [h.kinetic_at,evaluate_at,ne_eq,dotProduct_self_eq_zero]
  intro he
  exact h.self_of_nhds.2.1 (by rw [he,map_zero,LinearMap.zero_apply])

def field : Field s p where
  r := Null.atPoint h.data.label
  b := Null.atPoint h.data.mode
  F := h.sequence
  drift := h.drift
  wave := h.wave
  chain := h.chain
  energy := h.energy
  qinv := Classical.choose (Conic.inverse_of_value h.invertible)
  invert := Classical.choose_spec (Conic.inverse_of_value h.invertible)
  regular := h.regular
  curved := h.data.ordinary.1

end Solution

end Heat.Helmholtz.ScalarJet
