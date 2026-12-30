module

public import Heat.Flows.FiniteFlow

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace FiniteHeat
open Snapshot Heat.Helmholtz Quadratic Thermal
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b f g : Scalar} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t : ℝ} {n : ℕ}

variable {A : Coeff n →L[ℝ] Coeff n} {v : Coeff n} {S : Submodule ℝ (Coeff n)}

/-- Krylov subspace cut off before the kth power. -/
def chain (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) (k : ℕ) :=
  Submodule.span ℝ ((fun i : ℕ => (A ^ i) v) '' Iio k)

lemma chain_mono (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) : Monotone (chain A v) :=
  fun _ _ hij => Submodule.span_mono (image_mono (Iio_subset_Iio hij))

lemma chain_mem (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) {i k : ℕ} (h : i < k) :
    (A ^ i) v ∈ chain A v k :=
  Submodule.subset_span ⟨i,h,rfl⟩

lemma chain_step (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) (k : ℕ) {w : Coeff n}
    (hw : w ∈ chain A v k) : A w ∈ chain A v (k+1) := by
  have hs : chain A v k ≤ (chain A v (k+1)).comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hh := chain_mem A v (Nat.succ_lt_succ (show i < k from hi))
    rw [pow_succ'] at hh
    exact hh
  exact hs hw

theorem stop (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) :
    ∃ k ≤ n, chain A v (k+1) ≤ chain A v k := by
  by_contra! h
  have hh (k : ℕ) (hk : k ≤ n+1) : k ≤ Module.finrank ℝ (chain A v k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hm : chain A v k < chain A v (k+1) :=
        lt_of_le_not_ge (chain_mono A v (Nat.le_succ _)) (h k (by omega))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt hm))
  have hb := (hh (n+1) le_rfl).trans (Submodule.finrank_mono
    (show chain A v (n+1) ≤ (⊤ : Submodule ℝ (Coeff n)) from le_top))
  simp [Coeff] at hb

theorem chain_all (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) (i : ℕ) :
    (A ^ i) v ∈ chain A v n := by
  obtain ⟨k,hk,he⟩ := stop A v
  apply chain_mono A v hk
  induction i with
  | zero => exact he (chain_mem A v (Nat.zero_lt_succ _))
  | succ i ih =>
    rw [pow_succ']
    exact he (chain_step A v k ih)

lemma invariant (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) {w : Coeff n}
    (hw : w ∈ chain A v n) : A w ∈ chain A v n := by
  have hs : chain A v n ≤ (chain A v n).comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    have hh := chain_all A v (i+1)
    rw [pow_succ'] at hh
    exact hh
  exact hs hw


lemma evolve_mem (hs : ∀ w ∈ S, A w ∈ S) (hv : v ∈ S) (t : ℝ) :
    evolve A v t ∈ S := by
  let H := S.comap (ContinuousLinearMap.apply ℝ (Coeff n) v).toLinearMap
  have hh (k : ℕ) : (t • A)^k ∈ H := by
    induction k with
    | zero => rw [pow_zero];exact hv
    | succ k ih =>
      rw [pow_succ']
      exact S.smul_mem t (hs _ ih)
  change NormedSpace.exp (t • A) ∈ H
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact tsum_mem H.isClosed_of_finiteDimensional fun k => H.smul_mem _ (hh k)

lemma inverse (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) (t : ℝ) :
    evolve A (evolve A v t) (-t) = v := by
  have hm (D : Coeff n →L[ℝ] Coeff n) :
      D ∈ Metric.eball 0 (NormedSpace.expSeries ℝ (Coeff n →L[ℝ] Coeff n)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have he := NormedSpace.exp_add_of_commute_of_mem_ball (Commute.refl (t • A)).neg_left
    (hm _) (hm _)
  rw [neg_add_cancel,NormedSpace.exp_zero] at he
  unfold evolve
  rw [neg_smul]
  exact congrArg (fun D : Coeff n →L[ℝ] Coeff n => D v) he.symm

lemma orbit_closed (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) (hi : IsOpen I) :
    ∀ w ∈ Submodule.span ℝ (evolve A v '' I), A w ∈ Submodule.span ℝ (evolve A v '' I) := by
  let U := Submodule.span ℝ (evolve A v '' I)
  have hw (x : ℝ) (hx : x ∈ I) : evolve A v x ∈ U :=
    Submodule.subset_span (mem_image_of_mem _ hx)
  suffices U ≤ U.comap A.toLinearMap from fun _ hh => this hh
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  have ht := hasDerivAt_iff_tendsto_slope.mp (evolve_deriv A v s)
  change A (evolve A v s) ∈ U
  apply U.isClosed_of_finiteDimensional.mem_of_tendsto ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hi.mem_nhds hs)] with t ht'
  rw [slope_def_module]
  exact U.smul_mem _ (U.sub_mem (hw _ ht') (hw _ hs))

/-- On every open time set the snapshot span is recovered exactly
by the first n powers of the generator, starting at power zero. -/
theorem orbit_span (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) (hi : IsOpen I) (hn : I.Nonempty) :
    Submodule.span ℝ (evolve A v '' I) = chain A v n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨s,_,rfl⟩
    have hv := chain_all A v 0
    rw [pow_zero] at hv
    exact evolve_mem (fun _ hw => invariant A v hw) hv s
  obtain ⟨t,ht⟩ := hn
  have hh := orbit_closed A v hi
  have hv := evolve_mem hh (Submodule.subset_span (mem_image_of_mem _ ht)) (-t)
  rw [inverse] at hv
  have hw (i : ℕ) : (A^i) v ∈ Submodule.span ℝ (evolve A v '' I) := by
    induction i with
    | zero => rw [pow_zero];exact hv
    | succ i ih => rw [pow_succ'];exact hh _ ih
  rintro _ ⟨i,_,rfl⟩
  exact hw i

end FiniteHeat
end Heat.Flows
