module

public import Heat.Helmholtz.BiWaveData

@[expose] public section

/-! Every accepted state recovers a transnormal pair and a local triple. -/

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

def Regular (y : Slot → ℝ) (T : Slot → germs o) :=
  ConstantMode.Distinct (labels y) ∧ y (rate 4) ≠ 0 ∧ Guard (decodeA T) (decodeB T)

def Result (y : Slot → ℝ) (T : Slot → germs o) :=
  let a := decodeA T
  let b := decodeB T
  let m := labels y
  Pair (m 0) (m 1) (m 2) (m 3) a b ∧ Local (m 0) (m 1) (m 2) (m 3) a b ∧
    y (rate 4) ≠ 0 ∧ mix a b (y (rate 4)) = T root ∧ Chain (T root) (T ∘ value)

lemma Represents.realize (h : Represents φ T) (hm : ∀ j, evaluate o (T j) = y j)
    (hr : Regular y T) : Result y T := by
  have hp := (h.carries hm).pair hr.1 hr.2.2
  refine ⟨hp,hp.localize,hr.2.1,?_,h.chain⟩
  have hs : Send φ (const _ (data.label 4)) (T (rate 4)) := h (rate 4)
  rw [mix,decodeA,hs.const,hm,sub_add_cancel]

def project (q : Seed) (j) := state data j q

lemma decode_right (q : Seed) : decodeB (project q) = q.right :=
  congrFun right_identity q

lemma decode_left (q : Seed) : decodeA (project q) = q.left := by
  rw [decodeA,decode_right]
  exact congrFun left_identity q

lemma original (q : Seed) :
    Regular (evaluate _ ∘ project q) (project q) := by
  rw [Regular,decode_left,decode_right]
  have he : labels (evaluate _ ∘ project q) = q.label := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ⟨q.pair.distinct,q.nonzero,q.pair.regular⟩

end BiWave

end Heat.Helmholtz.Rational
