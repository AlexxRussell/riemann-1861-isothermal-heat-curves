module

public import Heat.Helmholtz.ConstantSpectrum
public import Heat.Helmholtz.BiWaveRegular

@[expose] public section

/-! The spectral and rank guards are rational in the state and a single layer of derivatives. -/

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

open ConstantMode (gate guardAt constants gaps)
open Parametric (field first_order)

def check : Ray.Test Slot := fun _ T =>
  gaps (labels T) * T (rate 4) * gate (decodeA T) (decodeB T)

def gateData : Batch Seed.center :=
  gaps (constants source) * const _ (data.label 4) * guardAt source.left source.right

lemma check_iff (hm : ∀ j, evaluate o (T j) = y j) :
    evaluate o (check o T) ≠ 0 ↔ Regular y T := by
  rw [check,map_mul,map_mul,ConstantMode.gaps_values
    (show ∀ j, evaluate o (labels T j) = labels y j from fun _ => hm _),hm,
    mul_ne_zero_iff,mul_ne_zero_iff,ConstantMode.gaps_ne,ConstantMode.gate_iff,Regular,and_assoc]

lemma check_good : Good (readAt Seed.center) gateData :=
  ((ConstantMode.gaps_good source).mul (show Good (readAt Seed.center)
    (const _ (data.label 4)) from fun x => x.nonzero)).mul source.guard

lemma Represents.marks (h : Represents φ T) (j) :
    Send φ (constants source j) (labels T j) := by
  fin_cases j
  · exact h (rate 0)
  · exact h (rate 1)
  · exact h (rate 2)
  exact h (rate 3)

lemma check_carries : Ray.Carries (state data) gateData check := by
  intro I s o φ T h
  have hr : Represents φ T := h
  exact ((ConstantMode.send_gaps hr.marks).mul (h (rate 4))).mul
    (ConstantMode.send_gate hr.left_right.1 hr.left_right.2)

lemma check_known : Known (readAt Seed.center) (field (state data)) gateData := by
  have hs i := first_order (knownLabel data i 2)
  have hm (j) : Known (readAt Seed.center) (field (state data)) (constants source j) := by
    fin_cases j
    · exact (hs 0).base
    · exact (hs 1).base
    · exact (hs 2).base
    exact (hs 3).base
  have hf := first_order (knownR data)
  have hl : Jet (field (state data)) 3 (lap data.R) := by
    rw [lap_sum]
    exact Jet.sum fun i => (hf.lower i).lower i
  have hb : Jet (field (state data)) 3 source.right := by
    rw [←right_identity]
    exact (hs 5).mul (hl.sub ((hs 0).mul hf.down.down))
  have ha : Jet (field (state data)) 3 source.left := by
    rw [←left_identity]
    exact hf.down.down.sub ((hs 4).mul hb)
  exact ((ConstantMode.known_gaps hm).mul (hs 4).base).mul (ConstantMode.known_guard ha hb)

end BiWave

end Heat.Helmholtz.Rational
