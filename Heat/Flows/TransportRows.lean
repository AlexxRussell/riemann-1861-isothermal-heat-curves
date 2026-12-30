module

public import Heat.Flows.TransportInterval
public import Mathlib.Analysis.Normed.Module.HahnBanach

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


variable [CompleteSpace E] [CompleteSpace F]

/-- Analytic coefficients and closure of the row system under differentiation
along a solution transport even infinitely many constraints at once. -/
theorem preserve {ι : Type*} (R : ι → ℝ → E →L[ℝ] F) (N : ι → ι)
    (ho : IsOpen J) (hc : IsPreconnected J) (hx : x ∈ J)
    (hC : AnalyticOnNhd ℝ C J) (hR : ∀ i, AnalyticOnNhd ℝ (R i) J)
    (hf : ∀ t ∈ J, HasDerivAt f (C t (f t)) t)
    (hd : ∀ i, ∀ t ∈ J, HasDerivAt (fun u => R i u (f u)) (R (N i) t (f t)) t)
    (h : ∀ i, R i x (f x) = 0) : ∀ t ∈ J, ∀ i, R i t (f t) = 0 := by
  intro t ht i
  by_contra hn
  obtain ⟨l,_,he⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hn)
  let v := fun i u => l (R i u (f u))
  have hv (j : ι) (u : ℝ) (hu : u ∈ J) : HasDerivAt (v j) (v (N j) u) u :=
    l.hasFDerivAt.comp_hasDerivAt u (hd j u hu)
  have hz := iterate ho hx N hv (fun j => by simp [v,h]) i
  have hb : ∀ y ∈ J, Controlled (v i) y := by
    intro y hy
    have ha : Along C f y := (ho.eventually_mem hy).mono hf
    have hw := (ha.bounds (hC y hy)).apply (hR i y hy)
    exact hw.apply (A := fun _ => l) analyticAt_const
  have h₀ := hz.propagate hb hc hx t ht
  exact hn (norm_eq_zero.mp (he.symm.trans h₀))

end Transport
end Heat.Flows
