module

public import Heat.Flows.SnapshotModel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


open Heat.Helmholtz
open scoped ContDiff


/-- Identify temperature fields that agree throughout the open domain. -/
def onDomain (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) : I → B → ℝ :=
  fun t x => u t x

/-- The specified property defines a vector space of actual solutions
of dimension n, ignoring arbitrary values outside the domain. -/
def Dimension (B : Set Point) (I : Set ℝ) (P : (ℝ → Scalar) → Prop) (n : ℕ) : Prop :=
  ∃ W : Submodule ℝ (I → B → ℝ), FiniteDimensional ℝ W ∧
    Module.finrank ℝ W = n ∧ ∀ u, P u ↔ onDomain B I u ∈ W

variable {B : Set Point} {I : Set ℝ} {u v : ℝ → Scalar}
    {n : ℕ} {P : (ℝ → Scalar) → Prop} {a b : Scalar} {x : Point}

open Snapshot

theorem restrict_eq : onDomain B I u = onDomain B I v ↔ Agrees B I u v := by
  constructor
  · intro h t ht x hx
    exact congrFun (congrFun h ⟨t,ht⟩) ⟨x,hx⟩
  intro h
  exact funext fun t => funext fun x => h t t.property x.property

theorem dimension_of_solution {F : (Fin n → ℝ) → ℝ → Scalar}
    (hadd : ∀ v w t x, F (v+w) t x = F v t x + F w t x)
    (hscale : ∀ (c : ℝ) v t x, F (c • v) t x = c * F v t x)
    (h : ∀ u, P u ↔ ∃! v, Agrees B I u (F v))
    (hinj : ∀ v w, Agrees B I (F v) (F w) → v = w) : Dimension B I P n := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (I → B → ℝ) :=
    { toFun := fun v => onDomain B I (F v)
      map_add' := fun v w => funext fun t => funext fun x => hadd v w t x
      map_smul' := fun c v => funext fun t => funext fun x => hscale c v t x }
  have hi : Function.Injective L := fun v w hv => hinj v w (restrict_eq.mp hv)
  refine ⟨LinearMap.range L,inferInstance,(LinearMap.finrank_range_of_inj hi).trans (by simp),
    fun u => ?_⟩
  rw [h]
  constructor
  · rintro ⟨v,hv,_⟩
    exact ⟨v,(restrict_eq.mpr hv).symm⟩
  rintro ⟨v,hv⟩
  exact ⟨v,restrict_eq.mp hv.symm,fun w hw => hi ((restrict_eq.mpr hw).symm.trans hv.symm)⟩

theorem Snapshot.Chart.spanning_iff (h : Chart B a b) (hx : x ∈ B)
    (hs : ∀ t ∈ I, ∀ x ∈ B, ContDiffAt ℝ 2 (u t) x)
    (hb : ∀ t ∈ I, basicOnArcs a b B (u t)) :
    Spanning u I x ↔ ∃ t ∈ I, ∃ s ∈ I, regular (u t) (u s) x := by
  refine ⟨spanning_pair,?_⟩
  rintro ⟨t,ht,s,hs',hr⟩
  let V := Submodule.span ℝ ((fun t => gradient (u t) x) '' I)
  have h₁ : V ≤ Submodule.span ℝ {gradient a x,gradient b x} := by
    unfold V
    rw [Submodule.span_le]
    rintro _ ⟨r,hw,rfl⟩
    obtain ⟨c,d,he⟩ := h.gradient_arc (hs r hw) (hb r hw) hx
    exact Submodule.mem_span_pair.mpr ⟨c,d,(he x (mem_arc a b hx)).symm⟩
  have h₂ : Submodule.span ℝ {gradient (u t) x,gradient (u s) x} ≤ V := by
    apply Submodule.span_mono
    exact insert_subset (mem_image_of_mem _ ht) (singleton_subset_iff.mpr (mem_image_of_mem _ hs'))
  exact le_antisymm ((Submodule.finrank_mono h₁).trans_eq (rank_of_regular (h.reg _ hx)))
    ((rank_of_regular hr).symm.trans_le (Submodule.finrank_mono h₂))


end Heat.Flows
