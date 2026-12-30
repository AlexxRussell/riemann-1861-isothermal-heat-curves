module

public import Heat.Helmholtz.BiWaveSeed

@[expose] public section

/-! Every transferred fourth jet reconstructs both modes and the speed profile, with no integration choices. -/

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

open Fiber.Envelope (shear shear_ana)
variable {T : Slot → germs o} {y : Slot → ℝ}
  {I : Type} {s : I → Batch Seed.center} {φ : Transfer s o} {q : Seed}

def Represents (φ : Transfer s o) (T : Slot → germs o) :=
  ∀ j, Send φ (state data j) (T j)

lemma Represents.R (h : Represents φ T) : Send φ data.R (T root) :=
  h root

lemma Represents.left_right (h : Represents φ T) :
    Send φ source.left (decodeA T) ∧ Send φ source.right (decodeB T) := by
  have hb : Send φ source.right (decodeB T) := by
    rw [←right_identity]
    exact (h (rate 5)).mul (h.R.lap.sub ((h (rate 0)).mul h.R))
  rw [←left_identity]
  exact ⟨h.R.sub ((h (rate 4)).mul hb),hb⟩

lemma Represents.carries (h : Represents φ T) (hm : ∀ j, evaluate o (T j) = y j) :
    ConstantMode.Carries φ source (labels y) (decodeA T) (decodeB T) := by
  refine ⟨fun i => ?_,h.left_right.1,h.left_right.2⟩
  fin_cases i
  · exact (show Send φ (const _ (data.label 0)) _ from h (rate 0)).rate (hm _)
  · exact (show Send φ (const _ (data.label 1)) _ from h (rate 1)).rate (hm _)
  · exact (show Send φ (const _ (data.label 2)) _ from h (rate 2)).rate (hm _)
  exact (show Send φ (const _ (data.label 3)) _ from h (rate 3)).rate (hm _)

lemma Represents.chain (h : Represents φ T) : Chain (T root) (T ∘ value) := by
  refine ⟨(h.R.gram h.R).eq (h (value 0)) data.profile.speed,fun j i => ?_⟩
  exact ((h (value j.castSucc)).grad i).eq ((h (value j.succ)).mul (h.R.grad i))
    (funext fun q => q.chain.step j i)

end BiWave

end Heat.Helmholtz.Rational
