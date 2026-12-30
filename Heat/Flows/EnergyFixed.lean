module

public import Heat.Flows.EnergyIterate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Energy
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]


namespace Root

variable (B : H →L[ℝ] H)

omit [CompleteSpace H] in
theorem cauchy (hb : ‖B‖ ≤ 1) : CauchySeq (approx B) := by
  have hu : BddAbove (Set.range bound) := ⟨1,by rintro _ ⟨n,rfl⟩; exact bound_one n⟩
  have h := Metric.cauchySeq_iff'.mp (tendsto_atTop_ciSup increasing hu).cauchySeq
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun n hn => ?_⟩
  have he := hN n hn
  rw [Real.dist_eq] at he
  rw [dist_eq_norm]
  exact (difference B hb hn).trans_lt ((le_abs_self _).trans_lt he)

omit [CompleteSpace H] in
lemma symmetric (hs : ∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫) (n : ℕ) (x y : H) :
    ⟪approx B n x,y⟫ = ⟪x,approx B n y⟫ := by
  induction n generalizing x y with
  | zero => simp [approx]
  | succ n ih =>
    rw [approx,step]
    change ⟪(1/2:ℝ) • (B x+approx B n (approx B n x)),y⟫ =
      ⟪x,(1/2:ℝ) • (B y+approx B n (approx B n y))⟫
    rw [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,hs,
      ih (approx B n x),ih x]

theorem fixed_point (hb : ‖B‖ ≤ 1) (hs : ∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫) :
    ∃ S : H →L[ℝ] H, ‖S‖ ≤ 1 ∧ (∀ x y, ⟪S x,y⟫ = ⟪x,S y⟫) ∧ S = step B S := by
  obtain ⟨S,hS⟩ := cauchySeq_tendsto_of_complete (cauchy B hb)
  refine ⟨S,le_of_tendsto' hS.norm (fun n => (op_bound B hb n).trans (bound_one n)),?_,?_⟩
  · intro x y
    have ha (z : H) : Tendsto (fun n => approx B n z) atTop (𝓝 (S z)) := by
      have hc : Continuous (fun A : H →L[ℝ] H => A z) := by fun_prop
      exact (hc.tendsto S).comp hS
    apply tendsto_nhds_unique ((ha x).inner (𝕜 := ℝ) tendsto_const_nhds)
    simp_rw [symmetric B hs]
    exact tendsto_const_nhds.inner (𝕜 := ℝ) (ha y)
  apply tendsto_nhds_unique (hS.comp (tendsto_add_atTop_nat 1))
  have ht := (tendsto_const_nhds (x := B) |>.add (hS.mul hS)).const_smul (1/2:ℝ)
  simpa only [Function.comp_def,approx,step] using ht

end Root
end Energy
end Heat.Flows
