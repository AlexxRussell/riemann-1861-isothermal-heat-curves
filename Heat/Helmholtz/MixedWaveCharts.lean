module

public import Heat.Helmholtz.MixedWaveGate

@[expose] public section

/-! A finite family of charts with up to eight unrestricted analytic scalar inputs realizes the independent-speed branch. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
open BiWave (mix)

open Ray (Path atWord jet_word)
variable {Ω : Type} {p : Ω → Point} {x : Ω}

open Realize (Send Transfer)
open ConstantMode (Pair Local Distinct Guard)
open Line (evaluate)
variable {o : Point} {a b : germs o} {μ ν σ c t : ℝ}

open Fiber.Envelope (shear shear_ana)
variable {T : Slot → germs o} {y : Slot → ℝ}
  {I : Type} {s : I → Batch Seed.center} {φ : Transfer s o} {q : Seed}

open ConstantMode (gate guardAt constants gaps)
open Parametric (field)

open Parametric (Menu LineChart FirstOrder GeneratesGuarded Certifies)
variable {r : ℤ} {C : LineChart (state data) r 8}
  {P : Poly (FirstOrder Slot)} {L : Menu (state data) 8}

def Sound (P : Poly (FirstOrder Slot)) (C : LineChart (state data) r 8) :=
  C.chart.count ≤ 8 ∧
    ∀ o z v, C.Passes P z v →
      (∃! ψ : C.Map o, C.chart.Solves z v ψ) ∧
        ∀ ψ : C.Map o, C.chart.Solves z v ψ → Result (z ∘ C.chart.old) (C.out ψ)

lemma sound (h : Certifies (state data) check P) (C : LineChart (state data) r 8) :
    Sound P C := by
  refine ⟨C.chart.bound,fun o z v hp => ⟨(C.chart.unique _ _ _).mp hp.1,fun ψ hs => ?_⟩⟩
  have hm : ∀ j, evaluate o (C.out ψ j) = (z ∘ C.chart.old) j := LineChart.initial hs
  obtain ⟨φ,hφ⟩ := LineChart.transferred hs
  exact (show Represents φ (C.out ψ) from hφ).realize hm ((check_iff hm).mp (h.passes hs hp))

def Charts (P : Poly (FirstOrder Slot)) (L : Menu (state data) 8) :=
  (∀ j, ∀ C ∈ L j, Sound P C) ∧ GeneratesGuarded (state data) L P (fun _ => True)

theorem charts : ∃ P L, Charts P L := by
  obtain ⟨P,hP⟩ := Parametric.decision check_carries check_good check_known
  obtain ⟨L,hL⟩ := full
  exact ⟨P,L,fun _ C _ => sound hP C,hL.guarded hP⟩

end MixedWave

end Heat.Helmholtz.Rational
