module

public import Heat.Helmholtz.MixedWaveSpatial

@[expose] public section

/-! Leading terms of the Laplacian in the two label variables. -/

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

variable {D : Bundle p} {v : Extended Slot (Fin 5) → ℝ}

lemma label_lap (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j) :
    Face D x v (d i (d j (lap (gram D.R D.R))))
      ((∑ k, four (BiWave.normal D.R x) (BiWave.normal D.B x) (top v) i j k k) +
        2 * readAt p x (D.W 1 1) * (BiWave.normal D.R x ⬝ᵥ cube v i j) +
        2 * readAt p x (D.W 0 2) * (BiWave.normal D.B x ⬝ᵥ cube v i j)) := by
  rw [D.speed,D.chart.lap,quartic_trace]
  have ht := ((knownPart D 1 0 (m:=2) (by decide) (by decide)).mul (knownTrace D)).add
    ((knownPart D 0 1 (m:=2) (by decide) (by decide)).mul (knownLapB D))
  have hu := peak₂ (knownPart D 2 0 (m:=1) (by decide) (by decide))
    ((knownR D).gram (knownR D)).down (profile₂ D x v i j 2) (zeroth D x v i j)
  have hw := peak₂ (knownPart D 0 2 (m:=1) (by decide) (by decide))
    ((knownB D).gram (knownB D)) (profile₂ D x v i j 0) (pure D x v i j)
  have hs := (((((ht.lower j).lower i).base.lead).add hu).add (label_mix D x v i j)).add hw
  simp only [d_add,read_gram] at hs ⊢
  convert hs using 1
  ring

lemma transfer (h : v ∈ Space D x) (i j) :
    4 * orth (hessian D x) (tensor v i j) +
      2 * (readAt p x (eta D)-readAt p x (D.W 1 1)) *
        (BiWave.normal D.R x ⬝ᵥ cube v i j) -
      2 * readAt p x (D.W 0 2) * (BiWave.normal D.B x ⬝ᵥ cube v i j) =
    ∑ k, four (BiWave.normal D.R x) (BiWave.normal D.B x) (top v) i j k k := by
  linear_combination Probe.unique h (spatial_lap h i j) (label_lap D x v i j)

end MixedWave

end Heat.Helmholtz.Rational
