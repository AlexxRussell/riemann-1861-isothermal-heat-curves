module

public import Heat.Flows.TransportEstimate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transport
open Metric
open scoped Interval ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} {C : ℝ → E →L[ℝ] E} {f : ℝ → E}
    {J : Set ℝ} {x y : ℝ} {n : ℕ}


def Along (C : ℝ → E →L[ℝ] E) (f : ℝ → E) (x : ℝ) :=
  ∀ᶠ y in 𝓝 x, HasDerivAt f (C y (f y)) y

lemma Along.smooth [CompleteSpace E] (h : Along C f x) (hc : AnalyticAt ℝ C x) : SmoothAt f x := by
  intro k
  induction k with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_,h,fun _ hz => hz.continuousAt.continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun z => (1 : ℝ →L[ℝ] ℝ).smulRight (C z (f z)),⟨_,h,fun _ hz => hz⟩,?_⟩
    exact contDiffAt_const.smulRight ((hc.contDiffAt (n := k)).clm_apply ih)

lemma Estimate.mono {b r s : ℝ} (h : Estimate f x b r n)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : r ≤ s) : Estimate f x b s n := by
  unfold Estimate at *
  exact h.trans (by gcongr)

lemma along_estimate [CompleteSpace E] {a b r : ℝ} (hc : AnalyticAt ℝ C x) (h : Along C f x)
    (hC : ∀ i, Estimate C x a r i) (h₀ : ‖f x‖ ≤ b)
    (hr : 0 ≤ r) (ha : a ≤ r) (n : ℕ) : Estimate f x b r n := by
  have hb := (norm_nonneg _).trans h₀
  have he : deriv f =ᶠ[𝓝 x] fun z => C z (f z) := h.mono fun _ hz => hz.deriv
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [Estimate] using h₀
    | succ n =>
      have hs := estimate_apply (n := n) (A := C) (fun _ => hc.contDiffAt)
        (h.smooth hc) (fun _ _ => hC _) (fun i hi => ih i (Nat.lt_succ_of_le hi))
      rw [Estimate,iteratedDeriv_succ',he.iteratedDeriv_eq n]
      refine hs.trans ?_
      rw [pow_succ]
      calc
        _ ≤ r*b*r^n*(↑(n+1).factorial : ℝ) := by gcongr
        _ = _ := by ring

lemma analytic_estimate [CompleteSpace E] (hf : AnalyticAt ℝ f x) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ n, Estimate f y b r n := by
  obtain ⟨b,r,hb,hr,he⟩ := Thermal.analytic_bounds hf
  exact ⟨b,r,hb,hr,he.mono fun _ hy n => by
    simpa only [Estimate,norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hy n⟩

end Transport
end Heat.Flows
