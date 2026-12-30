module

public import Heat.Helmholtz.MixedWaveWedge

@[expose] public section

/-! Store every speed chart for the second-mode independent branch in one rational family. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

open BiWave (Stack stack slot stack_jet stack_lower normal peak)
open Parametric (Extended augmented SpacePlus sensor AvailablePlus)
open Module (finrank)
variable {Ω : Type} {p : Ω → Point} {x : Ω}

open Realize (Send Transfer)
open ConstantMode (Pair Local Distinct Guard)
open Line (evaluate)
open Null (germs)
open BiWave (mix)
variable {o : Point} {a b u : germs o} {μ ν σ c τ : ℝ}

structure Seed where
  center : Point
  label : Fin 4 → ℝ
  k : ℝ
  left : germs center
  right : germs center
  W : Recovery.Rows center
  pair : Pair (label 0) (label 1) (label 2) (label 3) left right
  speed : Umbilic.speed (mix left right k) = W 0 0
  tracks : Recovery.Tracks (mix left right k) right W
  independent : evaluate center (W 0 1) ≠ 0

def Seed.r (q : Seed) := mix q.left q.right q.k

def source : ConstantMode.Source Seed.center where
  left := Seed.left
  right := Seed.right
  marks := fun i q => q.label i
  pair := Seed.pair

def data : Bundle Seed.center where
  label := fun i q => ![q.label 0,q.label 1,q.label 2,q.label 3,q.k] i
  R := Seed.r
  B := Seed.right
  W := fun l r q => q.W l r
  speed := funext fun q => (gram_value Seed.r Seed.r q).trans q.speed
  chart := fun l r i => funext fun q => q.tracks l r i
  drift := funext fun q => by
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,const,Matrix.cons_val]
    rw [lap,Seed.r,BiWave.drift q.pair,map_mul,map_sub]
  eigen := funext fun q => q.pair.second

def labels {R : Type} (T : Slot → R) : Fin 4 → R :=
  fun i => T (rate (Fin.castLE (by decide) i))

def decodeB (T : Slot → germs o) := T mode

def decodeA (T : Slot → germs o) := T root - T (rate 4) * decodeB T

lemma left_identity :
    data.R - const _ (data.label 4) * source.right = source.left :=
  funext fun _ => add_sub_cancel_right _ _

end MixedWave

end Heat.Helmholtz.Rational
