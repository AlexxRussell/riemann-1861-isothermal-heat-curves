module

public import Heat.Flows.FieldSample

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

open Fixed
variable {m : ℕ} {d : Point}

def globally (B : Set Point) (a b : Scalar) (I : Set ℝ) :=
  ∃ u, solves B (fibres a b) I u ∧ ∀ x ∈ B, Spanning u I x

def passes (ho : IsOpen B) (a b : Scalar) (m : ℕ) (v : core ho (fibres a b)) :=
  ∀ x : B, ∀ d, direction a b x d → sample ho (fibres a b) x d m v ≠ 0

theorem sample_spanning (h : Chart B a b) (hi : IsOpen I) (hj : IsPreconnected I)
    (r : I) (hr : ∀ x ∈ B, ∀ v, direction a b x v → small B (fibres a b) I x v m)
    (hu : solves B (fibres a b) I u) :
    (∀ x ∈ B, Spanning u I x) ↔
      passes h.dom a b m (atTime h.dom hi (fibres a b) r (asField h.dom hi hu)) := by
  have hs (x) (hx : x ∈ B) := spanning_iff h hx hu.1 (fun t ht => on_components (hu.2 t ht))
  constructor
  · intro hh x d hd
    exact (sample_test hj r x hu (hr x x.property d hd)).mp ((hs x x.property).mp
      (hh x x.property) d hd)
  intro hh x hx
  apply (hs x hx).mpr
  intro d hd
  exact (sample_test (ho := h.dom) (hi := hi) hj r ⟨x,hx⟩ hu (hr x hx d hd)).mpr (hh _ d hd)

theorem sample_range (h : Chart B a b) (hi : IsOpen I) (hj : IsPreconnected I)
    (r : I) (hr : ∀ x ∈ B, ∀ v, direction a b x v → small B (fibres a b) I x v m) :
    globally B a b I ↔ ∃ f : space h.dom hi (fibres a b),
      passes h.dom a b m (atTime h.dom hi (fibres a b) r f) := by
  constructor
  · rintro ⟨u,hu,hs⟩
    exact ⟨asField h.dom hi hu,(sample_spanning h hi hj r hr hu).mp hs⟩
  rintro ⟨f,hf⟩
  obtain ⟨u,hu,rfl⟩ := represent f
  exact ⟨u,hu,(sample_spanning h hi hj r hr hu).mpr hf⟩

/-- The rank-three case uses only f, Δf and Δ²f to test spanning.
The admissible spatial data satisfy a monic equation of order at
most four in the Laplacian. -/
theorem spatial_test (h : Chart B a b) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty)
    (hr : ∀ x ∈ B, ∀ v, direction a b x v → small B (fibres a b) I x v 3) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree ≤ 3 ∧
      (globally B a b I ↔ ∃ v : core h.dom (fibres a b),
        aeval (generator h.dom (fibres a b)) (X*P) v = 0 ∧ passes h.dom a b 3 v) := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨x,hx⟩ := hn
  obtain ⟨P,hm,hd,he,_⟩ := rank_three h hc hx hi hj ht hr
  refine ⟨P,hm,hd,?_⟩
  let r : I := ⟨t,ht⟩
  rw [sample_range h hi hj r hr]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,by rw [←atTime_polynomial,he,LinearMap.zero_apply,map_zero],hf⟩
  rintro ⟨v,hv,hv'⟩
  obtain ⟨f,rfl⟩ := (show v ∈ LinearMap.range (atTime h.dom hi (fibres a b) r) from by
    rw [range_eq r (monic_X.mul hm) he]; exact hv)
  exact ⟨f,hv'⟩

end Fields
end Heat.Flows
