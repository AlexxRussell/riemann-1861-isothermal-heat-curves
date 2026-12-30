module

public import Heat.Helmholtz.BiWaveShear

@[expose] public section

/-! All transnormal rank-one seeds form a single rational family in the space of fourth jets. -/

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
variable {Ω : Type} {p : Ω → Point} {x : Ω}
  {D : Bundle p} {v : Ends Slot → ℝ}

open Realize (Send Transfer)
open ConstantMode (Pair Local Distinct Guard)
open Line (evaluate)
variable {o : Point} {a b : germs o} {μ ν σ c t : ℝ}

structure Seed where
  center : Point
  label : Fin 4 → ℝ
  k : ℝ
  left : germs center
  right : germs center
  W : Fin 4 → germs center
  pair : Pair (label 0) (label 1) (label 2) (label 3) left right
  nonzero : k ≠ 0
  chain : Chain (mix left right k) W

def Seed.r (q : Seed) := mix q.left q.right q.k

def source : ConstantMode.Source Seed.center where
  left := Seed.left
  right := Seed.right
  marks := fun i q => q.label i
  pair := Seed.pair

def data : Bundle Seed.center where
  label := fun i q => ![q.label 0,q.label 1,q.label 2,q.label 3,q.k,
    (q.k * (q.label 1 - q.label 0))⁻¹] i
  R := Seed.r
  W := fun j q => q.W j
  profile := {
    speed := funext fun q => (gram_value Seed.r Seed.r q).trans q.chain.speed
    one := fun i => funext fun q => q.chain.step 0 i
    two := fun i => funext fun q => q.chain.step 1 i
    three := fun i => funext fun q => q.chain.step 2 i }
  wave := funext fun q => wave_mix q.pair q.k

def labels {R : Type} (T : Slot → R) : Fin 4 → R :=
  fun i => T (rate (Fin.castLE (by decide) i))

def decodeB (T : Slot → germs o) :=
  T (rate 5) * (Line.lap (T root) - T (rate 0) * T root)

def decodeA (T : Slot → germs o) := T root - T (rate 4) * decodeB T

lemma right_identity :
    const _ (data.label 5) * (lap data.R - const _ (data.label 0) * data.R) = source.right :=
  funext fun q => read_mix q.pair q.nonzero

lemma left_identity :
    data.R - const _ (data.label 4) * source.right = source.left :=
  funext fun _ => add_sub_cancel_right _ _

end BiWave

end Heat.Helmholtz.Rational
