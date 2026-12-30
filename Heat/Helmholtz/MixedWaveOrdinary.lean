module

public import Heat.Helmholtz.MixedWaveObstruct
public import Heat.Helmholtz.InputsNonzero

@[expose] public section

/-! The scalar matrix obstruction disappears on a dense open subset of each display. -/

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

lemma known_residue (D : Bundle p) : Known (readAt p) (state D) (residue D) := by
  have h₃ : Known (readAt p) (state D) 3 := by simpa using Known.nat (τ:=readAt p) (s:=state D) 3
  have h₄ : Known (readAt p) (state D) 4 := by simpa using Known.nat (τ:=readAt p) (s:=state D) 4
  have hB := (knownR D).down.gram (knownB D)
  have hR := (knownR D).gram (knownR D)
  have h₁ := (h₃.mul (knownW D 1 0 (by decide))).sub (Known.two.mul (knownTrace D).base)
  have h₂ := ((h₄.mul ((knownEta D 0).base.sub (knownW D 1 1 (by decide)))).mul hR.base)
  exact ((knownW D 0 2 (by decide)).mul hB.base).sub
    (((knownW D 0 1 (by decide)).mul h₁).add h₂)

lemma full : ∃ L : Parametric.Menu (state data) 8,
    Parametric.Complete (state data) L (fun _ => True) := by
  obtain ⟨L,hL⟩ := menu data
  refine ⟨L,fun A => ?_⟩
  obtain ⟨U,hU,dU,hU'⟩ := hL A
  obtain ⟨V,hV,dV,hV'⟩ := Parametric.rational_clear A (known_residue data)
  have hd : Dense (U ∩ V) := dense_of_mem_residual
    (inter_mem (residual_of_dense_open hU dU) (residual_of_dense_open hV dV))
  refine ⟨U ∩ V,hU.inter hV,hd,fun q hq h _ => hU' q hq.1 h ?_⟩
  refine ⟨independent q,q.independent,fun hc => ?_⟩
  obtain ⟨hne,he⟩ := scalar_forces q hc
  exact hne (hV' q hq.2 h he)

end MixedWave

end Heat.Helmholtz.Rational
