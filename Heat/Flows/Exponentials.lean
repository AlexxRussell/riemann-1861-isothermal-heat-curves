module

public import Heat.Flows.Calculus

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-- A finite superposition of distinct real exponentials has unique coefficients,
even when the identity is known only on a neighbourhood of a single point. -/
theorem exp_unique {ι : Type*} (s : Finset ι) (r c : ι → ℝ)
    (hr : Function.Injective r) {t₀ : ℝ}
    (h : ∀ᶠ t in 𝓝 t₀, ∑ i ∈ s, c i * exp (r i * t) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    have hd : ∀ᶠ t in 𝓝 t₀, ∑ i ∈ insert a s, r i * c i * exp (r i * t) = 0 := by
      filter_upwards [eventually_eventually_nhds.mpr h] with t ht
      have he : HasDerivAt (fun u => ∑ i ∈ insert a s, c i * exp (r i * u))
          (∑ i ∈ insert a s, r i * c i * exp (r i * t)) t := by
        refine HasDerivAt.fun_sum (A := fun i u => c i * exp (r i * u))
          (A' := fun i => r i * c i * exp (r i * t)) ?_
        intro i _
        compute_derivative
      exact he.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ht)
    have lower : ∀ᶠ t in 𝓝 t₀, ∑ i ∈ s, ((r i - r a) * c i) * exp (r i * t) = 0 := by
      filter_upwards [h,hd] with t ht dt
      rw [Finset.sum_insert ha] at ht dt
      calc
        _ = ∑ i ∈ s, (r i * c i * exp (r i * t) - r a * (c i * exp (r i * t))) := by
          exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linear_combination dt - r a * ht
    have hz : ∀ i ∈ s, c i = 0 := by
      intro i hi
      have hn : r i - r a ≠ 0 := sub_ne_zero.mpr (hr.ne (by rintro rfl; exact ha hi))
      exact (mul_eq_zero.mp (ih _ lower i hi)).resolve_left hn
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have he := h.self_of_nhds
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun j hj => by rw [hz j hj,zero_mul]),
        add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (exp_ne_zero _)
    · exact hz i hi

/-- On every nonempty open time interval the span of the snapshots of an
exponential sum coincides with the span of its coefficients. -/
theorem exponential_span {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (r : ι → ℝ)
    (hr : Function.Injective r) (w : ι → V) :
    Submodule.span ℝ ((fun t : ℝ => ∑ i, exp (r i * t) • w i) '' I) =
      Submodule.span ℝ (range w) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨t,_,rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    by_contra hn
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨t,ht⟩ := hi
    have hz : ∀ᶠ u in 𝓝 t, ∑ j, f (w j) * exp (r j * u) = 0 := by
      filter_upwards [ho.mem_nhds ht] with u hu
      have he : f (∑ j, exp (r j * u) • w j) = 0 :=
        hk (Submodule.subset_span ⟨u,hu,rfl⟩)
      simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using he
    exact hf (exp_unique Finset.univ r (fun j => f (w j)) hr hz i (Finset.mem_univ i))

end Heat.Flows
