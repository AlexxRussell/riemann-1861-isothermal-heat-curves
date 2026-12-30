module

public import Heat.Flows.HeatFamily

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

variable {B : Set Point} {I J : Set ℝ} {p : Point} {δ : ℝ} {u : ℝ → Scalar} {χ : Scalar}

lemma lag_margin (hi : IsOpen I) (hc : IsCompact J) (hj : J ⊆ I) :
    ∃ δ > 0, ∀ t ∈ J, ∀ s ∈ Icc 0 δ, lag t s ∈ I := by
  have ho : IsOpen ((fun z : ℝ × ℝ => lag z.1 z.2) ⁻¹' I) :=
    hi.preimage (by unfold lag;fun_prop)
  have hs : J ×ˢ ({0} : Set ℝ) ⊆ (fun z : ℝ × ℝ => lag z.1 z.2) ⁻¹' I := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    change s = 0 at hs
    simpa [lag,hs] using hj ht
  obtain ⟨U,V,_,hv,hu,h₀,hsub⟩ := generalized_tube_lemma hc isCompact_singleton ho hs
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hv.mem_nhds (h₀ (mem_singleton (0 : ℝ))))
  refine ⟨δ,hδ,fun t ht s hs => hsub (a := (t,s)) ⟨hu ht,hδ' ?_⟩⟩
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
  exact hs.2

theorem joint_data (ho : IsOpen B) (hi : IsOpen I) (h : ClassicalOn B I u)
    (hχ : ContDiff ℝ 2 χ) (hk : tsupport χ ⊆ B)
    (ht : ∀ t ∈ J, ∀ s ∈ Icc 0 δ, lag t s ∈ I) :
    JointData (fun t : J => masked χ u t) δ ∧
      JointData (fun t : J => defect (masked χ u t) (masked χ (timeLap u) t)) δ := by
  let τ := fun z : J × ℝ × Point => (lag z.1.val z.2.1,z.2.2)
  have hτ : Continuous τ := by unfold τ lag;fun_prop
  have hc : Continuous (fun z : J × ℝ × Point => z.2.2) := by fun_prop
  have hn {y : Point} (hy : y ∉ tsupport χ) (t : J) (s : ℝ) :
      ∀ᶠ z : J × ℝ × Point in 𝓝 (t,s,y), z.2.2 ∉ tsupport χ :=
    hc.continuousAt.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy)
  constructor
  · intro t s hs y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ.continuous.comp hc).continuousAt.mul
        ((h.field _ (ht t t.property s hs) _ (hk hy)).comp (f := τ) (x := (t,s,y))
          hτ.continuousAt)
    apply (show ContinuousAt (fun _ : J × ℝ × Point => (0:ℝ)) (t,s,y) from continuousAt_const).congr
    filter_upwards [hn hy t s] with z hz
    exact (mask_zero hz u z.1 z.2.1).eq_of_nhds.symm
  intro t s hs y
  by_cases hy : y ∈ tsupport χ
  · have h₁ : ContinuousAt (fun z : J × ℝ × Point => laplacian χ z.2.2 * u (τ z).1 z.2.2)
        (t,s,y) :=
      ((lap_cont hχ).comp hc).continuousAt.mul
        ((h.field _ (ht t t.property s hs) _ (hk hy)).comp
          (f := τ) (x := (t,s,y)) hτ.continuousAt)
    have h₂ (i) : ContinuousAt (fun z : J × ℝ × Point =>
        coordinate i χ z.2.2 * coordinate i (u (τ z).1) z.2.2) (t,s,y) :=
      ((partial_cont (hχ.of_le (by decide)) i).comp hc).continuousAt.mul
        ((h.grad _ (ht t t.property s hs) _ (hk hy) i).comp
          (f := τ) (x := (t,s,y)) hτ.continuousAt)
    have hsum : ContinuousAt (fun z : J × ℝ × Point =>
        ∑ i, coordinate i χ z.2.2 * coordinate i (u (τ z).1) z.2.2) (t,s,y) := by
      simp only [Fin.sum_univ_three]
      exact ((h₂ 0).add (h₂ 1)).add (h₂ 2)
    apply (h₁.add ((continuousAt_const (y := (2:ℝ))).mul hsum)).congr
    filter_upwards [hτ.continuousAt.eventually ((hi.prod ho).mem_nhds
      (show τ (t,s,y) ∈ I ×ˢ B from ⟨ht t t.property _ hs,hk hy⟩))] with z hz
    change laplacian χ z.2.2 * u (τ z).1 z.2.2 +
        2 * (∑ i, coordinate i χ z.2.2 * coordinate i (u (τ z).1) z.2.2) =
      laplacian (fun w => χ w * u (τ z).1 w) z.2.2 - χ z.2.2 * laplacian (u (τ z).1) z.2.2
    rw [lap_product hχ.contDiffAt (h.heat _ hz.1 _ hz.2).1]
    ring
  · apply (show ContinuousAt (fun _ : J × ℝ × Point => (0:ℝ)) (t,s,y) from continuousAt_const).congr
    filter_upwards [hn hy t s] with z hz
    exact (defect_zero hz u z.1 z.2.1).symm


end Thermal
open Thermal

/-- One power series in the Banach space of continuous functions of
time represents a classical heat solution on a common spatial germ
for every time in a given nonempty compact subset of the open interval. -/
theorem ClassicalOn.uniform_analytic {B : Set Point} {I J : Set ℝ} {p : Point}
    {u : ℝ → Scalar} (h : ClassicalOn B I u) (ho : IsOpen B) (hi : IsOpen I)
    (hp : p ∈ B) (hc : IsCompact J) (hn : J.Nonempty) (hj : J ⊆ I) :
    letI : CompactSpace J := isCompact_iff_compactSpace.mp hc
    ∃ F : Point → C(J,ℝ), AnalyticAt ℝ F p ∧ ∀ᶠ x in 𝓝 p, ∀ t : J, F x t = u t x := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hc
  have : Nonempty J := hn.to_subtype
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  let χ : ContDiffBump p := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  have hk : tsupport (χ : Scalar) ⊆ B := by
    rw [χ.tsupport_eq]
    exact hsub
  obtain ⟨δ,hδ,ht⟩ := lag_margin hi hc hj
  have hl (t : J) := localize ho hi h (χ.contDiff (n := 2)) χ.hasCompactSupport
    χ.eventuallyEq_one hk hδ (ht t t.property)
  obtain ⟨hv,hd⟩ := joint_data ho hi h (χ.contDiff (n := 2)) hk ht
  obtain ⟨F,hF,he⟩ := family_analytic hl hv hd
  refine ⟨F,hF,?_⟩
  filter_upwards [χ.eventuallyEq_one,he] with z hz he' t
  rw [he']
  simp [masked,hz,lag]


end Heat.Flows
