module

public import Heat.Helmholtz.BiWaveState

@[expose] public section

/-! Read the full leading tensor and the highest speed-profile gradient from a formal variation. -/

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

abbrev index (j k l m : Axis) : Slot := spatial (slot ![m,l,k,j] le_rfl)

def tensor (v : Ends Slot → ℝ) : Fifth := fun i j k l m => v (i,index j k l m)

def last (v : Ends Slot → ℝ) : Point := fun j => v (j,value 3)

lemma measured (D : Bundle p) (x : Ω) (v : Ends Slot → ℝ) :
    Measured (state D) (slopes (state D)) x v D.R (tensor v) :=
  fun i j k l m => Lead.variable (u:=slopes (state D)) (i,index j k l m)

lemma smooth (h : v ∈ SpaceAt (state D) x) : Smooth (tensor v) :=
  (measured D x v).smooth h (knownTrace D)

lemma forced (h : v ∈ SpaceAt (state D) x) :
    Forced (tensor v) (normal D.R x) (last v) :=
  (measured D x v).forced h D.profile (knownR D) (knownW D)
    (fun i => Lead.variable (u:=slopes (state D)) (i,value 3))

lemma kills (h : v ∈ SpaceAt (state D) x) (hn : normal D.R x ≠ 0) :
    Flat (tensor v) (normal D.R x) :=
  (forced h).flat (smooth h) hn

lemma knownWLow (D : Bundle p) {j : Fin 4} (hj : j ≠ 3) (i : Axis) :
    Known (readAt p) (state D) (d i (D.W j)) := by
  fin_cases j
  · change Known _ _ (d i (D.W 0))
    rw [D.profile.one]
    exact (knownW _ _).mul ((knownR _).lower i).base
  · change Known _ _ (d i (D.W 1))
    rw [D.profile.two]
    exact (knownW _ _).mul ((knownR _).lower i).base
  · change Known _ _ (d i (D.W 2))
    rw [D.profile.three]
    exact (knownW _ _).mul ((knownR _).lower i).base
  exact (hj rfl).elim

end BiWave

end Heat.Helmholtz.Rational
