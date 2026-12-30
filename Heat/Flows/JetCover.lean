module

public import Heat.Flows.JetHigh

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open Avoid

variable {a b : Scalar} {p v : Point} {d k : ℕ}


def Thin (B : Set Point) (I : Set ℝ) (a b : Scalar) (R : Point → Point → Prop) :=
  ∃ s : Set (Piece B I a b), s.Countable ∧
    ∀ p ∈ B, ∀ v, Fixed.direction a b p v → R p v → ∃ S ∈ s, S.sees p v

/-- The high-rank set requires no hypothesis on its decomposition.
Ordinary three-dimensional projective charts suffice. -/
theorem high_cover (h : Chart B a b) (hi : IsOpen I) :
    Thin B I a b (fun p v => ¬Fixed.small B (fibres a b) I p v 3) := by
  let H := {y : Point × Point | y.1 ∈ B ∧ Fixed.direction a b y.1 y.2 ∧
    ¬Fixed.small B (fibres a b) I y.1 y.2 3}
  choose S hS using fun (y : Point × Point) (hy : y ∈ H) =>
    local_high h hi hy.1 hy.2.1 hy.2.2
  obtain ⟨t,ht,hh⟩ := (HereditarilyLindelofSpace.isLindelof H).elim_nhds_subcover'
    (fun y hy => {z : Point × Point | (S y hy).sees z.1 z.2}) hS
  refine ⟨(fun y : H => S y y.property) '' t,ht.image _,fun p hp v hv hr => ?_⟩
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hh (show (p,v) ∈ H from ⟨hp,hv,hr⟩))
  exact ⟨_,⟨y,hy,rfl⟩,hy'⟩

def Spanners (h : Chart B a b) (hi : IsOpen I) : Set (Data h.dom hi (fibres a b)) :=
  {F | ∀ p ∈ B, Spanning (field F) I p}

theorem detects_all (h : Chart B a b) (hi : IsOpen I) (F : Data h.dom hi (fibres a b)) :
    F ∈ Spanners h hi ↔
      ∀ p ∈ B, ∀ v, Fixed.direction a b p v → probe h.dom hi (fibres a b) p v F ≠ 0 := by
  have hf := solves_field F
  have he (p) (hp : p ∈ B) := Fixed.spanning_iff h hp hf.1 (fun t ht => on_components (hf.2 t ht))
  constructor
  · intro hu p hp v hv
    obtain ⟨t,ht,ht'⟩ := (he _ hp).mp (hu _ hp) v hv
    rw [probe_signal F hp]
    exact fun hn => ht' (congrFun hn ⟨t,ht⟩)
  intro hu p hp
  apply (he _ hp).mpr
  intro v hv
  by_contra! hn
  apply hu _ hp _ hv
  rw [probe_signal F hp]
  exact funext fun t => hn _ t.property

end JetSpace
end Heat.Flows
