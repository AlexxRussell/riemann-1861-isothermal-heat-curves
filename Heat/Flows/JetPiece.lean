module

public import Heat.Flows.JetMoves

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


/-- Each parameter set may be a compact subset of an ordinary
differentiable chart. Hausdorff dimension is enough, with no boundary
conditions on the subset. -/
structure Piece (B : Set Point) (I : Set ℝ) (a b : Scalar) where
  dim : ℕ
  rank : ℕ
  K : Set (Space dim)
  compact : IsCompact K
  thin : dimH K < rank
  loc : Space dim → Point
  dir : Space dim → Point
  inside : ∀ z ∈ K, loc z ∈ B
  genuine : ∀ z ∈ K, Fixed.direction a b (loc z) (dir z)
  position : ∀ z ∈ K, DifferentiableAt ℝ loc z
  vector : ∀ z ∈ K, DifferentiableAt ℝ dir z
  large : ∀ z ∈ K, high (Fixed.traces B (fibres a b) I (loc z) (dir z)) rank

def represents (a b : Scalar) (p v q w : Point) :=
  pair a b q = pair a b p ∧ ∃ c : ℝ, c ≠ 0 ∧ Fixed.projection a b q w = c • Fixed.projection a b p v

def Piece.sees (S : Piece B I a b) (p v : Point) :=
  ∃ z ∈ S.K, represents a b p v (S.loc z) (S.dir z)

def Piece.passes (S : Piece B I a b) (ho : IsOpen B) (hi : IsOpen I) :
    Set (Data ho hi (fibres a b)) :=
  {F | ∀ z ∈ S.K, probe ho hi (fibres a b) (S.loc z) (S.dir z) F ≠ 0}

lemma Piece.dense (S : Piece B I a b) (ho : IsOpen B) (hi : IsOpen I) :
    IsOpen (S.passes ho hi) ∧ Dense (S.passes ho hi) := by
  have hh := Avoid.patch (P := moves ho hi (fibres a b) S.loc S.dir) (b := 0)
    S.compact
    (fun z hz => moves_joint ho hi _ (S.inside z hz) (S.position z hz).continuousAt
      (S.vector z hz).continuousAt)
    (fun z hz => moves_smooth ho hi _ (S.inside z hz) (S.position z hz) (S.vector z hz))
    (fun _ _ _ => differentiableAt_const _) S.thin (fun z hz => by
      unfold moves
      rw [probe_range ho hi _ (S.inside z hz)]
      exact S.large z hz)
  simpa only [good,moves,Pi.zero_apply,add_zero,passes] using hh

lemma Piece.detects (S : Piece B I a b) (h : Chart B a b) {F : Data h.dom hi (fibres a b)}
    (hp : p ∈ B) (hs : S.sees p v) (hf : F ∈ S.passes h.dom hi) :
    probe h.dom hi (fibres a b) p v F ≠ 0 := by
  obtain ⟨z,hz,hq,c,_,he⟩ := hs
  intro hn
  apply hf z hz
  rw [probe_signal F hp] at hn
  rw [probe_signal F (S.inside z hz),
    Fixed.transport h hp ⟨S.inside z hz,congrFun hq 0,congrFun hq 1⟩ he (solves_field F),hn,smul_zero]

end JetSpace
end Heat.Flows
