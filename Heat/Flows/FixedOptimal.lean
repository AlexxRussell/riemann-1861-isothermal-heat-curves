module

public import Heat.Flows.FixedPowers

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

open TimeSpace Polynomial
variable {e : Point} {P : ℝ[X]} {n : ℕ}

def annihilates (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ)
    (p : Point) (P : ℝ[X]) : Prop :=
  ∀ u, solves B E I u → ∀ t ∈ I, applied P u p t = 0

lemma annihilation (h : Chart B a b) (hp : p ∈ B) (hi : IsOpen I)
    (hd : projection a b p d = e₁) (he : projection a b p e = e₂)
    (hw : closed (traces B (fibres a b) I p d ⊔ traces B (fibres a b) I p e)) :
    annihilates B (fibres a b) I p P ↔ aeval hw.D P = 0 := by
  let W := traces B (fibres a b) I p d ⊔ traces B (fibres a b) I p e
  have hall (v) : traces B (fibres a b) I p v ≤ W := all_traces h hp hd he v
  constructor
  · intro hm
    let H := (LinearMap.ker (aeval hw.D P)).map W.subtype
    have hh (v : Point) : traces B (fibres a b) I p v ≤ H := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      let f : W := ⟨_,hall v (trace_mem hu p v)⟩
      refine ⟨f,LinearMap.mem_ker.mpr ?_,rfl⟩
      apply Subtype.ext
      funext t
      rw [←applied_eval h.dom hi hp hu hw (f := f) (d := v) rfl,hm _ hu _ t.property,zero_dotProduct]
      rfl
    have hl : W ≤ H := sup_le (hh d) (hh e)
    ext f : 1
    obtain ⟨g,hg,he'⟩ := hl f.property
    have hgf : g = f := Subtype.ext he'
    exact hgf ▸ LinearMap.mem_ker.mp hg
  intro hh u hu t ht
  apply dotProduct_eq_zero_iff.mp
  intro v
  let f : W := ⟨_,hall v (trace_mem hu p v)⟩
  rw [applied_eval h.dom hi hp hu hw (f := f) (d := v) rfl P ⟨t,ht⟩,hh]
  rfl

theorem optimal (h : Chart B a b) (hp : p ∈ B) (hi : IsOpen I)
    (hc : IsPreconnected I) (ht : t ∈ I)
    (hm : ∀ v, direction a b p v → small B (fibres a b) I p v n) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree ≤ n ∧
      (∀ Q, annihilates B (fibres a b) I p Q ↔ P ∣ Q) ∧
      ∀ k, (∀ v, direction a b p v → small B (fibres a b) I p v k) ↔ P.natDegree ≤ k := by
  obtain ⟨d,e,hd,he⟩ := dual_directions (h.reg _ hp)
  let W := traces B (fibres a b) I p d ⊔ traces B (fibres a b) I p e
  have hw : closed W := (invariant h.dom hi hp).sup (invariant h.dom hi hp)
  obtain ⟨hf,hn⟩ := joint_rank h.dom hp hi hc ht hd he hm
  have hdg := minimal_degree hw hi hc ht
  refine ⟨minpoly ℝ hw.D,minpoly.monic (LinearMap.isIntegral hw.D),hdg.trans_le hn,?_,?_⟩
  · intro Q
    rw [annihilation h hp hi hd he hw]
    refine ⟨minpoly.dvd ℝ hw.D,?_⟩
    rintro ⟨R,rfl⟩
    rw [map_mul,show aeval hw.D (minpoly ℝ hw.D) = 0 from minpoly.aeval ℝ hw.D,zero_mul]
  intro k
  rw [hdg]
  refine ⟨fun h' => (joint_rank h.dom hp hi hc ht hd he h').2,fun hk v _ => ?_⟩
  have hs : traces B (fibres a b) I p v ≤ W := all_traces h hp hd he v
  exact ⟨FiniteDimensional.of_injective _ (Submodule.inclusion_injective hs),
    (Submodule.finrank_mono hs).trans hk⟩

theorem low_rank (h : Chart B a b) (hp : p ∈ B) (hi : IsOpen I)
    (hc : IsPreconnected I) (ht : t ∈ I)
    (hm : ∀ v, direction a b p v → small B (fibres a b) I p v 3)
    (hb : ¬ B₁ B (fibres a b) I a b p) :
    ∃ P : ℝ[X], P.Monic ∧ (P.natDegree = 2 ∨ P.natDegree = 3) ∧
      annihilates B (fibres a b) I p P ∧
      ∀ Q, annihilates B (fibres a b) I p Q → P ∣ Q := by
  obtain ⟨P,hP,hn,hq,hd⟩ := optimal h hp hi hc ht hm
  have hh : ¬ P.natDegree ≤ 1 := fun he => hb ((hd 1).mpr he)
  exact ⟨P,hP,by omega,(hq _).mpr (dvd_refl _),fun Q => (hq Q).mp⟩

end Fixed
end Heat.Flows
