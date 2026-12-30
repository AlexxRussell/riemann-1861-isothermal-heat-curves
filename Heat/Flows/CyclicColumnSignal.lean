module

public import Heat.Flows.CyclicColumnHeat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cyclic
open Snapshot FiniteHeat

variable {n d : ℕ} {G : Coeff n →ₗ[ℝ] Point} {A : Coeff n →L[ℝ] Coeff n}
    {v : Coeff n} {x : Point} {E : Point → Point → Prop} {B : Set Point}
    {ho : IsOpen B} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

open Thermal
variable {H : Point → Coeff n} {c : Coeff n} {t : ℝ}

open Fixed

lemma value_analytic (h : ColumnOn B E A H) (hx : x ∈ B) (i : Fin n) (d : Point) :
    AnalyticOnNhd ℝ (value (mode A H i) x d) univ := by
  have eq (j : Fin 3) (s : ℝ) : coordinate j (mode A H i s) x =
      observeAt A i s (dir j H x) :=
    dir_linear ((h.smooth _ hx).differentiableAt (by decide)) (observeAt A i s) j
  have ha (j : Fin 3) (s : ℝ) : AnalyticAt ℝ (fun r => observeAt A i r (dir j H x)) s :=
    ((ContinuousLinearMap.apply ℝ ℝ (dir j H x)).analyticAt _).comp (observeAt_analytic A i s)
  intro s _
  unfold value
  simp only [gradient,dot₃,eq]
  exact (((ha 0 s).mul analyticAt_const).add ((ha 1 s).mul analyticAt_const)).add
    ((ha 2 s).mul analyticAt_const)

lemma shift_start (h : ColumnOn B E (companion c) H) (hd : 2 ≤ n) (hx : x ∈ B) :
    timeLap (first c hd H) 0 x = H x ⟨1,by omega⟩ := by
  have he : first c hd H 0 = fun y => H y ⟨0,by omega⟩ := by
    funext y
    rw [first,evolve_zero]
  rw [timeLap,he,h.equation x hx]
  change (if h : 0+1 < n then H x ⟨0+1,h⟩ else ∑ j, c j * H x j) = _
  rw [dite_eq_left (by omega)]

lemma zero_signal (h : ColumnOn B E (companion c) H) (ho : IsOpen B) (hd : 2 ≤ n)
    (hx : x ∈ B) (hi : IsOpen I) (hn : I.Nonempty) {d : Point}
    (hz : ∀ s ∈ I, value (first c hd H) x d s = 0) :
    gradient (fun z => H z ⟨0,by omega⟩) x ⬝ᵥ d = 0 ∧
    gradient (fun z => H z ⟨1,by omega⟩) x ⬝ᵥ d = 0 := by
  obtain ⟨s,hs⟩ := hn
  have ha : AnalyticOnNhd ℝ (value (first c hd H) x d) univ :=
    value_analytic h hx ⟨0,by omega⟩ d
  have he : value (first c hd H) x d = fun _ => 0 :=
    funext fun _ => ha.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => 0) analyticOnNhd_const isPreconnected_univ (mem_univ s)
      ((hi.eventually_mem hs).mono hz) (mem_univ _)
  have hf : first c hd H 0 = fun y => H y ⟨0,by omega⟩ := by
    funext y
    rw [first,evolve_zero]
  have hl : timeLap (first c hd H) 0 =ᶠ[𝓝 x] fun y => H y ⟨1,by omega⟩ :=
    (ho.eventually_mem hx).mono fun _ hy => shift_start h hd hy
  have hh : ClassicalOn B univ (first c hd H) := (h.solves ho ⟨0,by omega⟩).1
  have hd' := value_deriv ho isOpen_univ hh hx (mem_univ 0) d
  rw [he] at hd'
  rw [← hf,← grad_congr hl]
  exact ⟨congrFun he 0,hd'.unique (hasDerivAt_const _ _)⟩

end Cyclic
end Heat.Flows
