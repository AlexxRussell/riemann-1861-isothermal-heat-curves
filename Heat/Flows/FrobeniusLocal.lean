module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : ℝ → E → E} {a b c t : ℝ} {K : ℝ≥0} {f g : ℝ → E}


/-- A uniform Lipschitz estimate on the whole state space, needed on
a compact time interval only. -/
structure Control (F : ℝ → E → E) (a b : ℝ) (K : ℝ≥0) : Prop where
  cont : ∀ z, ContinuousOn (fun s => F s z) (Icc a b)
  lip : ∀ s ∈ Icc a b, LipschitzWith K (F s)
  zero : ∀ s ∈ Icc a b, F s 0 = 0

def Sol (F : ℝ → E → E) (a b : ℝ) (f : ℝ → E) :=
  ∀ s ∈ Icc a b, HasDerivWithinAt f (F s (f s)) (Icc a b) s

omit [NormedSpace ℝ E] in
lemma Control.mono (h : Control F a b K) {u v : ℝ} (hs : Icc u v ⊆ Icc a b) :
    Control F u v K := ⟨fun z => (h.cont z).mono hs,
      fun _ ht => h.lip _ (hs ht),fun _ ht => h.zero _ (hs ht)⟩

omit [NormedSpace ℝ E] in
lemma Control.bound (h : Control F a b K) (ht : t ∈ Icc a b) (z : E) :
    ‖F t z‖ ≤ K * ‖z‖ := by
  have hh := (h.lip _ ht).dist_le_mul z 0
  rwa [h.zero _ ht,dist_zero_right,dist_zero_right] at hh

variable [CompleteSpace E]

theorem Control.short (h : Control F a b K) (hc : c ∈ Icc a b)
    (hs : 2 * (K:ℝ) * (b-a) ≤ 1) (z : E) :
    ∃ f, f c = z ∧ Sol F a b f := by
  let t₀ : Icc a b := ⟨c,hc⟩
  have hp : IsPicardLindelof F t₀ z ‖z‖₊ 0 (2*K*‖z‖₊) K := by
    refine ⟨fun _ ht => (h.lip _ ht).lipschitzOnWith,fun w _ => h.cont w,?_,?_⟩
    · intro s ht w hw
      have hd : ‖w-z‖ ≤ ‖z‖ := by simpa [mem_closedBall,dist_eq_norm] using hw
      have hw' : ‖w‖ ≤ ‖z‖ + ‖z‖ := by
        simpa using (norm_add_le (w-z) z).trans (add_le_add_left hd _)
      push_cast
      exact (h.bound ht w).trans (by nlinarith [mul_le_mul_of_nonneg_left hw' K.coe_nonneg])
    · simp only [NNReal.coe_zero,sub_zero,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnNorm,t₀]
      have he : max (b-c) (c-a) ≤ b-a := max_le (by linarith [hc.1]) (by linarith [hc.2])
      have h' := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(K:ℝ))).trans hs
      nlinarith [mul_le_mul_of_nonneg_right h' (norm_nonneg z)]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

end Frobenius
end Heat.Flows
