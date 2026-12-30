module

public import Heat.Helmholtz.ConstantCases

@[expose] public section

/-! The three finite line constructions and the global distance branch of the constant third mode. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Fiber.Envelope (shear)
open MixedWave (Stationary)
variable {B : Set Point} {a b c : Scalar} {μ ν σ d r s : ℝ}
open Parametric (Menu FirstOrder)
open Classical

structure Atlas where
  order4 : Poly (FirstOrder MixedWave.Slot)
  eight : Menu (MixedWave.state MixedWave.data) 8
  order5 : Poly (FirstOrder BiWave.Slot)
  four : Menu (BiWave.state BiWave.data) 4
  order6 : Poly (FirstOrder WideWave.Slot)
  eighteen : Menu (WideWave.state WideWave.source) 18

structure Verified (L : Atlas) : Prop where
  independent : MixedWave.Charts L.order4 L.eight
  transnormal : BiWave.Charts L.order5 L.four
  general : WideWave.Charts L.order6 L.eighteen

def Oriented (L : Atlas) (B : Set Point) (a b : Scalar) (μ ν σ d t : ℝ) :=
  if Active B (shear a b t) (speedSq (shear a b t)) then
    Generic B (MixedWave.Recovers L.order4 L.eight a b μ ν σ d t)
  else if t = 0 then
    ∃ A F, DistancePair B a b μ ν A F
  else
    Generic B (BiWave.Recovers L.order5 L.four a b μ ν σ d t)

def Generated (L : Atlas) (B : Set Point) (a b : Scalar) (μ ν σ d : ℝ) : Case → Prop
  | .general => Generic B (WideWave.Recovers L.order6 L.eighteen a b μ ν σ d)
  | .direct r => Oriented L B a b μ ν σ d r
  | .reverse => Oriented L B b a ν μ σ d 0

theorem atlas : ∃ L, Verified L := by
  obtain ⟨P₄,L₄,h₄⟩ := MixedWave.charts
  obtain ⟨P₅,L₅,h₅⟩ := BiWave.charts
  obtain ⟨P₆,L₆,h₆⟩ := WideWave.charts
  exact ⟨⟨P₄,L₄,P₅,L₅,P₆,L₆⟩,h₄,h₅,h₆⟩

end ConstantMode

end Heat.Helmholtz.Rational
