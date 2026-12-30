module

public import Heat.Helmholtz.BiWaveSmooth

@[expose] public section

/-! Finite coordinate words through a prescribed order form a rational jet state. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

open Ray (Path atWord jet_word)
variable {Ω I J : Type} [Fintype J] {p : Ω → Point}
  {s : I → Batch p} {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {f g : Batch p} {n : ℕ} {F G : ℝ}

abbrev Stack (n : ℕ) := Σ k : Fin (n+1), Path k.val

def stack (n : ℕ) (f : Batch p) (w : Stack n) := atWord w.1.val f w.2

def slot {n k : ℕ} (w : Path k) (h : k ≤ n) : Stack n :=
  ⟨⟨k,Nat.lt_succ_of_le h⟩,w⟩

lemma stack_jet {c : Stack n → I} (h : ∀ j, s (c j) = stack n f j) :
    Jet s n f := by
  induction n with
  | zero =>
    have he : s (c (slot ![] le_rfl)) = f := h _
    rw [←he]
    exact Known.coord _
  | succ n ih =>
    refine Ray.extend_jet (ih (c:=fun j => c (slot j.2 (by omega))) ?_) (fun w => ?_)
    · intro j
      exact h _
    rw [←show s (c (slot w le_rfl)) = atWord (n+1) f w from h _]
    exact Known.coord _

lemma atWord_comm (i : Axis) (f : Batch p) (w : Path n) :
    d i (atWord n f w) = atWord n (d i f) w := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [atWord,ih,d_comm,atWord]

lemma stack_lower (h : Jet s n f) (w : Stack n) (hw : w.1.val < n) (i : Axis) :
    Known (readAt p) s (d i (stack n f w)) := by
  rw [stack,atWord_comm]
  exact jet_word ((h.le hw).lower i) _

end BiWave

end Heat.Helmholtz.Rational
