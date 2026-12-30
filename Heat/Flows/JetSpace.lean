module

public import Heat.Flows.JetClosed
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}


variable {F G : Ambient B I}

/-- All coordinate derivatives change linearly when two solutions
are combined, independently of their behavior outside the domain. -/
theorem mixed (ho : IsOpen B) (hi : IsOpen I) (hF : Equations E F) (hG : Equations E G)
    (r s : ℝ) : Equations E (r • F+s • G) := by
  let u := recover (F [])
  let v := recover (G [])
  let w : ℝ → Scalar := fun t x => r*u t x+s*v t x
  have hu := hF.solution ho hi
  have hv := hG.solution ho hi
  have hw : solves B E I w := Fields.linear ho hi hu hv r s
  have he (l : Word) {t : ℝ} {x : Point} (ht : t ∈ I) (hx : x ∈ B) :
      spatialJet l w t x = r*spatialJet l u t x + s*spatialJet l v t x := by
    induction l generalizing x with
    | nil => rfl
    | cons i l ih =>
      have hg : spatialJet l w t =ᶠ[𝓝 x] fun y =>
          r*spatialJet l u t y + s*spatialJet l v t y :=
        (ho.eventually_mem hx).mono fun _ hy => ih hy
      simp only [spatialJet]
      rw [coord_congr hg]
      simpa only [add_zero] using coord_affine
        (((hu.1.spatialJet_solution ho hi l).heat t ht x hx).1.differentiableAt (by decide))
        (((hv.1.spatialJet_solution ho hi l).heat t ht x hx).1.differentiableAt (by decide))
        r s 0 i
  apply Recorded.implies _ ho hi hw
  intro l t ht x hx
  rw [he l ht hx,recover_mem _ ht hx]
  change r*F l (⟨t,ht⟩,⟨x,hx⟩) + s*G l (⟨t,ht⟩,⟨x,hx⟩) = _
  rw [←recover_mem _ ht hx,←recover_mem _ ht hx,hF.recorded ho l _ ht hx,hG.recorded ho l _ ht hx]

def compatible (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) :
    Submodule ℝ (Ambient B I) where
  carrier := {F | Equations E F}
  zero_mem' := by
    have hu := Fields.constant B E I 0
    obtain ⟨F,hF⟩ := exists_record ho hi hu.1
    have he := hF.implies ho hi hu
    simpa using mixed ho hi he he 0 0
  add_mem' := by intro F G hF hG; simpa using mixed ho hi (E := E) (F := F) (G := G) hF hG 1 1
  smul_mem' := by intro c F hF; simpa using mixed ho hi (E := E) (F := F) (G := F) hF hF c 0

instance complete : CompleteSpace ↥(compatible ho hi E) :=
  (closed ho hi E).completeSpace_coe

instance secondCountable : SecondCountableTopology ↥(compatible ho hi E) := by
  let : LocallyCompactSpace B := ho.locallyCompactSpace
  let : LocallyCompactSpace I := hi.locallyCompactSpace
  let : SecondCountableTopology (Ambient B I) := by
    unfold Ambient Word
    infer_instance
  exact TopologicalSpace.Subtype.secondCountableTopology {F : Ambient B I | Equations E F}

instance baire : BaireSpace ↥(compatible ho hi E) := by
  let : LocallyCompactSpace B := ho.locallyCompactSpace
  let : LocallyCompactSpace I := hi.locallyCompactSpace
  let : Filter.IsCountablyGenerated (uniformity (Ambient B I)) := by
    unfold Ambient Word
    infer_instance
  let : Filter.IsCountablyGenerated (uniformity ↥(compatible ho hi E)) := by
    change Filter.IsCountablyGenerated (uniformity {F : Ambient B I // Equations E F})
    rw [uniformity_subtype]
    infer_instance
  infer_instance

end JetSpace
end Heat.Flows
