module

public import Heat.Flows.TransportTaylor
public import Mathlib.Topology.Connected.Clopen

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


variable {g : ℝ → ℝ}

lemma Controlled.smooth (hc : Controlled g x) : SmoothAt g x := by
  obtain ⟨_,_,_,_,h⟩ := hc
  exact h.self_of_nhds.1

lemma Vanish.clopen (hc : Controlled g x) : ∀ᶠ y in 𝓝 x, Vanish g x ↔ Vanish g y := by
  by_cases h : Vanish g x
  · have hz : g =ᶠ[𝓝 x] (0 : ℝ → ℝ) := h.local_zero hc
    filter_upwards [eventually_eventually_nhds.mpr hz] with y hy
    exact iff_of_true h (fun n => (Filter.EventuallyEq.iteratedDeriv_eq n hy).trans
      iteratedDeriv_const_zero)
  have hn : ∃ n : ℕ, iteratedDeriv n g x ≠ 0 := not_forall.mp h
  obtain ⟨n,hn⟩ := hn
  have ht : ContinuousAt (fun y => ‖iteratedDeriv n g y‖) x := by
    simp_rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ((hc.smooth n).continuousAt_iteratedFDeriv le_rfl).norm
  filter_upwards [ht.eventually (lt_mem_nhds (norm_pos_iff.mpr hn))] with y hy
  exact iff_of_false h fun hh => (norm_pos_iff.mp hy) (hh n)

theorem Vanish.propagate (hc : ∀ y ∈ J, Controlled g y) (hJ : IsPreconnected J)
    (hx : x ∈ J) (h : Vanish g x) : ∀ y ∈ J, g y = 0 := fun _ hy =>
  Vanish.zero ((hJ.induction₂ (fun u v => Vanish g u ↔ Vanish g v)
    (fun _ hu => (Vanish.clopen (hc _ hu)).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp h)

variable {ι : Type*} {v : ι → ℝ → ℝ}

lemma iterate (ho : IsOpen J) (hx : x ∈ J) (N : ι → ι)
    (hv : ∀ i, ∀ t ∈ J, HasDerivAt (v i) (v (N i) t) t)
    (h : ∀ i, v i x = 0) : ∀ i, Vanish (v i) x := by
  intro i n
  induction n generalizing i with
  | zero => simpa using h i
  | succ n ih =>
    have hd : deriv (v i) =ᶠ[𝓝 x] v (N i) :=
      (ho.eventually_mem hx).mono fun t ht => (hv i t ht).deriv
    rw [iteratedDeriv_succ',hd.iteratedDeriv_eq n]
    exact ih _

end Transport
end Heat.Flows
