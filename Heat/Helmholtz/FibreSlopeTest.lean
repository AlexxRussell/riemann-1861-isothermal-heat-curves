module

public import Heat.Helmholtz.FibreProfiles

@[expose] public section

/-! A finite correspondence contains each possible value of the derivative of a promoted obstruction. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

variable {T : Point → Set ℝ} {o : Point} {G : Scalar} {z : ℝ}

open Null (atPoint diff)
variable {A B C : Scalar} {U V W : germs o}

open ScalarJet (GA Uses derivativeFamily)
open Heat.Helmholtz.Invertible (Tracks run bend Bin simple)
open Conic (RingC)
variable {H : Fin 3 → germs o} {S : Invertible.Sheet H} {ζ : GA o}
  {g : Point → ℂ} {i : Fin 3}

open Ray (Seed PairSeed Pattern Readout Extended Coordinate)
variable {t : Pattern} {R : Readout} {e : Test (Extended t)} {r : PairSeed t R}

variable {P : Profiles} {M N : Scalar} {F : Fin t.1.val → Point → ℂ}

def table (P : Profiles) (R : Readout) (t : Pattern) (y : Point) (z : Fin t.1.val → ℂ) :
    Index (Extended t) → ℝ
  | .inl (b,j) => edge P R b j y
  | .inr (.inl j) => faces P j y
  | .inr (.inr (i,b)) => if b then (z i).im else (z i).re

def plot (P : Profiles) (R : Readout) (e : Test (Extended t)) (y : Point)
    (z : Fin t.1.val → ℂ) := applyAt (start e.order (table P R t y z)) e.slope

def points (M N : Scalar) (t : Pattern) (y : Point) :=
  ∀ i : Fin t.1.val, ↥(simple (chosen M N (t.2 i)) y)

def values (P : Profiles) (R : Readout) (e : Test (Extended t)) (M N : Scalar)
    (y : Point) : Set ℝ :=
  Set.range (fun z : points M N t y => plot P R e y (fun i => (z i).val))

lemma finite_values (P : Profiles) (R : Readout) (e : Test (Extended t)) (M N : Scalar)
    (y : Point) : (values P R e M N y).Finite := by
  let _ (i : Fin t.1.val) := (Invertible.finite_simple (chosen M N (t.2 i)) y).fintype
  have : Finite (points M N t y) := by unfold points;infer_instance
  exact Set.finite_range _

def Reflects (r : PairSeed t R) (F : Fin t.1.val → Point → ℂ) :=
  ∀ i, Shows (fun y => (F i y).re) (r.labels.root i).re ∧
    Shows (fun y => (F i y).im) (r.labels.root i).im

lemma Reflects.row (h : Fits P r.seed) (hF : Reflects r F) (j : Index (Extended t)) :
    Shows (fun y => table P R t y (fun i => F i y) j) (read r j) := by
  rcases j with ⟨b,j⟩|j|⟨i,(_|_)⟩
  · exact h.edge b j
  · exact h.faces j
  · exact (hF i).1
  exact (hF i).2

end Fibre

end Heat.Helmholtz.Rational
