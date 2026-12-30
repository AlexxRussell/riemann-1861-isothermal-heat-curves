module

public import Heat.Helmholtz.WideWaveGate

@[expose] public section

/-! A finite collection of rational line charts with at most eighteen unrestricted analytic functions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open ConstantMode (Pair)
open Parametric (Menu LineChart FirstOrder GeneratesGuarded Certifies)

structure Seed where
  center : Point
  label : Fin 4 → ℝ
  a : germs center
  b : germs center
  pair : Pair (label 0) (label 1) (label 2) (label 3) a b

def source : ConstantMode.Source Seed.center where
  left := Seed.a
  right := Seed.b
  marks := fun i x => x.label i
  pair := Seed.pair

variable {r : ℤ} {P : Poly (FirstOrder Slot)} {L : Menu (state source) 18}

def Sound (P : Poly (FirstOrder Slot)) (C : LineChart (state source) r 18) :=
  C.chart.count ≤ 18 ∧
    ∀ o z v, C.Passes P z v →
      (∃! ψ : C.Map o, C.chart.Solves z v ψ) ∧
        ∀ ψ : C.Map o, C.chart.Solves z v ψ → Result (z ∘ C.chart.old) (C.out ψ)

lemma sound (h : Certifies (state source) check P) (C : LineChart (state source) r 18) :
    Sound P C := by
  refine ⟨C.chart.bound,fun o z v hp => ⟨(C.chart.unique _ _ _).mp hp.1,fun ψ hs => ?_⟩⟩
  have hm : ∀ j, evaluate o (C.out ψ j) = (z ∘ C.chart.old) j := LineChart.initial hs
  obtain ⟨φ,hφ⟩ := LineChart.transferred hs
  exact realize hφ hm (h.passes hs hp)

def Charts (P : Poly (FirstOrder Slot)) (L : Menu (state source) 18) :=
  (∀ j, ∀ C ∈ L j, Sound P C) ∧
    GeneratesGuarded (state source) L P (fun x => Clear x.a x.b)

theorem charts : ∃ P L, Charts P L := by
  obtain ⟨P,hP⟩ := Parametric.decision (check_carries source) (check_good source)
    (check_known source)
  obtain ⟨L,hL⟩ := menu source
  exact ⟨P,L,fun _ C _ => sound hP C,hL.guarded hP⟩

end WideWave

end Heat.Helmholtz.Rational
