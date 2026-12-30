module

public import Heat.Flows.HeatCommute
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open scoped ContDiff
variable {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar} {p : Point}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : Point → E}

lemma dir_comm (h : AnalyticAt ℝ F p) (i j : Fin 3) :
    dir i (dir j F) p = dir j (dir i F) p := by
  have hd (v w : Point) : fderiv ℝ (fun y => fderiv ℝ F y w) p v =
      fderiv ℝ (fderiv ℝ F) p v w := by
    rw [fderiv_clm_apply h.fderiv.differentiableAt (differentiableAt_const w)]
    simp
  unfold dir
  rw [hd,hd]
  exact (h.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq _ _

omit [CompleteSpace E] in
lemma dir_add (h : AnalyticAt ℝ F p) (k : AnalyticAt ℝ G p) (i : Fin 3) :
    dir i (F+G) p = dir i F p + dir i G p := by
  rw [dir,fderiv_add h.differentiableAt k.differentiableAt]
  rfl

lemma dir_trace (h : AnalyticAt ℝ F p) (i : Fin 3) :
    dir i (traceLap F) p = traceLap (dir i F) p := by
  have hd (j : Fin 3) := ana_dir (ana_dir h j) j
  have hs (j : Fin 3) : dir i (dir j (dir j F)) p = dir j (dir j (dir i F)) p := by
    rw [dir_comm (ana_dir h j) i j]
    have he : dir i (dir j F) =ᶠ[𝓝 p] dir j (dir i F) :=
      h.eventually_analyticAt.mono fun _ hx => dir_comm hx i j
    rw [dir,he.fderiv_eq]
    rfl
  rw [traceLap,dir_add (F := dir 0 (dir 0 F) + dir 1 (dir 1 F)) ((hd 0).add (hd 1)) (hd 2),
    dir_add (hd 0) (hd 1),hs,hs,hs]
  rfl

end

theorem classical_of_windows (hs : ∀ t ∈ I, ∀ p ∈ B, ∃ a b, t ∈ Ioo a b ∧
    ∃ F : Point → C(Icc a b,ℝ), Represents F u p ∧ IntegralLaw F (traceLap F) p) :
    ClassicalOn B I u := by
  constructor
  · intro t ht p hp
    obtain ⟨a,b,hh,F,hF,he⟩ := hs t ht p hp
    have ha := ((ContinuousMap.evalCLM ℝ (⟨t,Ioo_subset_Icc_self hh⟩ : Icc a b)).analyticAt
      (F p)).comp hF.1
    exact ⟨(ha.congr (hF.eval (Ioo_subset_Icc_self hh))).contDiffAt,he.deriv hF hF.lap hh⟩
  · intro t ht p hp
    obtain ⟨_,_,hh,_,hF,_⟩ := hs t ht p hp
    exact hF.cont hh
  · intro t ht p hp i
    obtain ⟨_,_,hh,_,hF,_⟩ := hs t ht p hp
    exact (hF.partial i).cont hh
  · intro t ht p hp
    obtain ⟨_,_,hh,_,hF,_⟩ := hs t ht p hp
    exact hF.lap.cont hh

end Thermal
open Thermal

variable {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar} {p : Point}


/-- On open domains the time derivative of a classical heat solution
is itself a classical solution. -/
theorem ClassicalOn.derivative (h : ClassicalOn B I u) (ho : IsOpen B) (hi : IsOpen I) :
    ClassicalOn B I (timeLap u) := by
  apply classical_of_windows
  intro t ht p hp
  obtain ⟨a,b,ht',F,hF,he⟩ := window_solution ho hi h ht hp
  exact ⟨a,b,ht',traceLap F,hF.lap,he.trace hF.1 hF.lap.1⟩

theorem ClassicalOn.coordinate_solution (h : ClassicalOn B I u)
    (ho : IsOpen B) (hi : IsOpen I) (i : Fin 3) :
    ClassicalOn B I (fun t => coordinate i (u t)) := by
  apply classical_of_windows
  intro t ht p hp
  obtain ⟨a,b,ht',F,hF,he⟩ := window_solution ho hi h ht hp
  refine ⟨a,b,ht',dir i F,hF.partial i,fun s r => ?_⟩
  filter_upwards [hF.1.eventually_analyticAt,he.partial hF.1 hF.lap.1 i s r] with x hx hh
  rw [← dir_trace hx i]
  exact hh


open scoped ContDiff

theorem ClassicalOn.time_smooth (h : ClassicalOn B I u)
    (ho : IsOpen B) (hi : IsOpen I) (hp : p ∈ B) :
    ContDiffOn ℝ ∞ (fun t => u t p) I := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing u with
  | zero =>
    apply contDiffOn_zero.mpr
    exact fun t ht => (h.heat t ht p hp).2.continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hi]
    refine ⟨fun t ht => (h.heat t ht p hp).2.differentiableAt.differentiableWithinAt,
      fun hn => ?_,(ih (h.derivative ho hi)).congr (fun t ht => (h.heat t ht p hp).2.deriv)⟩
    simp at hn

theorem ClassicalOn.iterated_time (h : ClassicalOn B I u)
    (ho : IsOpen B) (hi : IsOpen I) (hp : p ∈ B) (n : ℕ) {t : ℝ} (ht : t ∈ I) :
    iteratedDeriv n (fun s => u s p) t = (timeLap^[n] u) t p := by
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero,Function.iterate_zero_apply]
  | succ n ih =>
    have hc : ClassicalOn B I (timeLap^[n] u) := by
      clear ih
      induction n with
      | zero => exact h
      | succ n hn => rw [Function.iterate_succ_apply']; exact hn.derivative ho hi
    have he : iteratedDeriv n (fun s => u s p) =ᶠ[𝓝 t] fun s => (timeLap^[n] u) s p :=
      (show ∀ᶠ s in 𝓝 t, s ∈ I from hi.mem_nhds ht).mono fun _ hs => ih hs
    rw [iteratedDeriv_succ,he.deriv_eq,Function.iterate_succ_apply']
    exact (hc.heat t ht p hp).2.deriv

/-- A list records a finite sequence of coordinate derivatives,
including repeated directions, applied at each time. -/
def spatialJet : List (Fin 3) → (ℝ → Scalar) → ℝ → Scalar
  | [], v => v
  | i :: l, v => fun t => coordinate i (spatialJet l v t)

theorem ClassicalOn.spatialJet_solution (h : ClassicalOn B I u)
    (ho : IsOpen B) (hi : IsOpen I) (l : List (Fin 3)) :
    ClassicalOn B I (spatialJet l u) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.coordinate_solution ho hi i

theorem ClassicalOn.mixed_smooth (h : ClassicalOn B I u)
    (ho : IsOpen B) (hi : IsOpen I) (hp : p ∈ B) (l : List (Fin 3)) :
    ContDiffOn ℝ ∞ (fun t => spatialJet l u t p) I :=
  (h.spatialJet_solution ho hi l).time_smooth ho hi hp


end Heat.Flows
