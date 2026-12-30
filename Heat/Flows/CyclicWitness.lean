module

public import Heat.Flows.CyclicSpanning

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

variable {U : Set Point}


structure Witness (B : Set Point) (E : Point → Point → Prop) (x : Point)
    (d : ℕ) (c : Coeff d) (hd : 2 ≤ d) (H : Point → Coeff d) : Prop where
  data : ∀ i, spatial B E (fun y => H y i)
  independent : regular (fun y => H y ⟨0,by omega⟩) (fun y => H y ⟨1,by omega⟩) x
  equation : ∀ y ∈ B, ∀ i, laplacian (fun z => H z i) y = companion c (H y) i
  heat : solves B E univ (first c hd H)
  full : ∀ᶠ y in 𝓝 x, ∀ J : Set ℝ, IsOpen J → J.Nonempty → Spanning (first c hd H) J y

/-- A single spanning solution gives a real cyclic witness near the
prescribed point. The new witness is defined on the original domain
for all times and works on every nonempty open time set. -/
theorem witness (h : Chart U a b) (hs : U ⊆ B)
    (hd : ∀ y ∈ U, ∀ z ∈ U, arcs U a b y z → E y z)
    (hx : x ∈ U) (ho : IsOpen B) [FiniteDimensional ℝ (core ho E)]
    (hi : IsOpen I) (hj : IsPreconnected I) (hu : solves B E I u) (hr : Spanning u I x) :
    ∃ d ≤ Module.finrank ℝ (core ho E), ∃ (c : Coeff d) (hk : 2 ≤ d) (H : Point → Coeff d),
      Witness B E x d c hk H := by
  let e := (Module.finBasis ℝ (core ho E)).equivFun
  obtain ⟨v,d,c,hk,hn,hc,hv⟩ := selected_cycle e hi hj (hs hx) hu hr
  refine ⟨d,hn,c,hk,column e v d,?_,column_reg e hv hk,fun _ hy => column_lap e hc hy,?_,?_⟩
  · intro i
    rw [column_eq]
    exact (field_stable _ _).spatial
  · rw [realization e hc hk]
    exact flow_solves e v isOpen_univ
  rw [realization e hc hk]
  have hh := near ((field_stable e v).spatial.1 _ (hs hx))
    ((field_stable e (matrix e v)).spatial.1 _ (hs hx)) hv
  filter_upwards [h.dom.mem_nhds hx,hh] with y hy hr'
  exact fun _ hi' hn' => spans e h hs hd hy hi' hn' hr'

end Cyclic
end Heat.Flows
