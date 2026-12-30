module

public import Heat.Flows.SeriesCover

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Series
open scoped RealInnerProductSpace lp
open InnerProductSpace TopologicalSpace


abbrev Domain := ℓ²(ℕ,ℝ)

lemma countable : SecondCountableTopology Domain := by
  let b : HilbertBasis ℕ ℝ Domain := .ofRepr (.refl _ _)
  have hd : Dense (Submodule.span ℝ (range b) : Set Domain) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  have hs : SeparableSpace Domain := by
    apply isSeparable_univ_iff.mp
    rw [←hd.closure_eq]
    exact (Set.countable_range b).isSeparable.span.closure
  infer_instance

/-- Every linear constraint is repeated at arbitrarily high indices.
A finite energy code must consequently satisfy it exactly. -/
def repeatRows (L : ℕ → Domain →L[ℝ] ℝ) (i : ℕ) : Domain →L[ℝ] ℝ :=
  L (Nat.unpair i).1

lemma repeat_finite (L : ℕ → Domain →L[ℝ] ℝ) (x : Domain) :
    Summable (fun i => (repeatRows L i x)^2) ↔ ∀ j, L j x = 0 := by
  constructor
  · intro h j
    have ht : Tendsto (Nat.pair j) atTop atTop :=
      tendsto_atTop_mono (Nat.right_le_pair j) tendsto_id
    have hg : Tendsto (fun _ : ℕ => (L j x)^2) atTop (𝓝 0) := by
      simpa [Function.comp_def,repeatRows] using h.tendsto_atTop_zero.comp ht
    exact sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hg)
  intro h
  simp [repeatRows,h]

variable (K : Submodule ℝ Domain)

theorem constraints (hk : IsClosed (K : Set Domain)) :
    ∃ L : ℕ → Domain →L[ℝ] ℝ, ∀ x, (∀ i, L i x = 0) ↔ x ∈ K := by
  let := countable
  let d := denseSeq ↥(Kᗮ)
  refine ⟨fun i => innerSL ℝ (d i).val,fun x => ?_⟩
  have he : Kᗮᗮ = K := K.orthogonal_orthogonal_eq_closure.trans
    (Submodule.ext fun _ => show _ ∈ closure (K : Set Domain) ↔ _ by rw [hk.closure_eq]; rfl)
  conv_rhs => rw [← he]
  constructor
  · intro hh y hy
    have hg : Continuous (fun z : ↥(Kᗮ) => ⟪z.val,x⟫) :=
      continuous_subtypeVal.inner continuous_const
    have hh' : range d ⊆ {z : ↥(Kᗮ) | ⟪z.val,x⟫ = 0} := by
      rintro _ ⟨i,rfl⟩
      exact hh i
    exact closure_minimal hh' (isClosed_eq hg continuous_const)
      (denseRange_denseSeq ↥(Kᗮ) ⟨y,hy⟩)
  exact fun h i => h (d i).val (d i).property

end Series
end Heat.Flows
