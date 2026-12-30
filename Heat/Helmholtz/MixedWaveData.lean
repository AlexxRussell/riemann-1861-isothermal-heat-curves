module

public import Heat.Helmholtz.MixedWaveOrdinary

@[expose] public section

/-! Transferred coordinates recover both modes and the binary speed relation. -/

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

open Fiber.Envelope (shear shear_ana)
variable {T : Slot → germs o} {y : Slot → ℝ}
  {I : Type} {s : I → Batch Seed.center} {φ : Transfer s o} {q : Seed}

def Represents (φ : Transfer s o) (T : Slot → germs o) :=
  ∀ j, Send φ (state data j) (T j)

lemma Represents.root_eq (h : Represents φ T) : Send φ data.R (T root) :=
  h root

lemma Represents.left_right (h : Represents φ T) :
    Send φ source.left (decodeA T) ∧ Send φ source.right (decodeB T) := by
  have hb : Send φ source.right (decodeB T) := h mode
  rw [←left_identity]
  exact ⟨h.root_eq.sub ((h (rate 4)).mul hb),hb⟩

lemma Represents.carries (h : Represents φ T) (hm : ∀ j, evaluate o (T j) = y j) :
    ConstantMode.Carries φ source (labels y) (decodeA T) (decodeB T) := by
  refine ⟨fun i => ?_,h.left_right.1,h.left_right.2⟩
  fin_cases i
  · exact (show Send φ (const _ (data.label 0)) _ from h (rate 0)).rate (hm _)
  · exact (show Send φ (const _ (data.label 1)) _ from h (rate 1)).rate (hm _)
  · exact (show Send φ (const _ (data.label 2)) _ from h (rate 2)).rate (hm _)
  exact (show Send φ (const _ (data.label 3)) _ from h (rate 3)).rate (hm _)

abbrev transverse : Slot := value ⟨1,0⟩

structure Profile (T : Slot → germs o) : Prop where
  speed : Umbilic.speed (T root) = T (value ⟨0,0⟩)
  chain : ∀ (n : Fin 3) (a : Fin (n.val+1)) (i),
    Line.grad (T (value ⟨n.castSucc,a⟩)) i =
      T (value ⟨n.succ,a.succ⟩) * Line.grad (T root) i +
      T (value ⟨n.succ,a.castSucc⟩) * Line.grad (T mode) i

lemma Represents.profile (h : Represents φ T) : Profile T := by
  refine ⟨(h.root_eq.gram h.root_eq).eq (h (value ⟨0,0⟩)) data.speed,fun n a i => ?_⟩
  exact ((h (value ⟨n.castSucc,a⟩)).grad i).eq
    (((h (value ⟨n.succ,a.succ⟩)).mul (h.root_eq.grad i)).add
      ((h (value ⟨n.succ,a.castSucc⟩)).mul ((h mode).grad i))) (row_succ data n.val a i)

lemma Profile.gradient (h : Profile T) :
    Line.grad (Umbilic.speed (T root)) =
      T (value ⟨1,1⟩) • Line.grad (T root) + T transverse • Line.grad (T mode) := by
  rw [h.speed]
  exact funext (h.chain 0 0)

end MixedWave

end Heat.Helmholtz.Rational
