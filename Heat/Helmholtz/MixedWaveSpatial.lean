module

public import Heat.Helmholtz.MixedWaveGram

@[expose] public section

/-! Leading terms of the spatial Laplacian. -/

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

variable {f g : Batch p} {F G : ℝ}

lemma twice (hf : Jet (state D) 1 f) (h : Face D x v (d i (d j f)) F) :
    Face D x v (d i (d j (2*f))) (2*F) := by
  simpa only [map_ofNat] using drop Jet.two hf h

lemma spatial_lap (h : v ∈ Space D x) (i j) :
    Face D x v (d i (d j (lap (gram D.R D.R))))
      (4 * orth (hessian D x) (tensor v i j) + 2 * readAt p x (eta D) *
        (BiWave.normal D.R x ⬝ᵥ cube v i j)) := by
  rw [bochner,drift_gram,d_add,d_add]
  have h₁ := twice (knownCurvature D) (bend h i j)
  have h₂ := (knownLabel D 0 2).mul ((knownR D).gram (knownR D))
  have h₃ := (knownR D).down.gram (knownB D)
  have h₄ := drop (knownEta D 2) h₃ (mixed D x v i j)
  have hc : Face D x v (d i (d j (const p (D.label 0)*gram D.R D.R +
      eta D * gram D.R D.B))) (0+readAt p x (eta D) * (BiWave.normal D.R x ⬝ᵥ cube v i j)) := by
    rw [d_add,d_add]
    exact (((h₂.lower j).lower i).base.lead).add h₄
  convert h₁.add (twice (h₂.down.add ((knownEta D 1).mul h₃)) hc) using 1
  ring

lemma zeroth (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j) :
    Face D x v (d i (d j (gram D.R D.R))) 0 :=
  ((((knownR D).gram (knownR D)).lower j).lower i).base.lead

lemma label_mix (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j) :
    Face D x v (d i (d j (2*D.W 1 1*gram D.R D.B)))
      (2*(two (BiWave.normal D.R x) (BiWave.normal D.B x) (top v) i j 1 *
        readAt p x (gram D.R D.B) + readAt p x (D.W 1 1) *
        (BiWave.normal D.R x ⬝ᵥ cube v i j))) := by
  rw [mul_assoc]
  have hf := knownPart D 1 1 (m:=1) (by decide) (by decide)
  have hg := (knownR D).down.gram (knownB D)
  exact twice (hf.mul hg) (peak₂ hf hg (profile₂ D x v i j 1) (mixed D x v i j))

end MixedWave

end Heat.Helmholtz.Rational
