module

public import Heat.Helmholtz.RationalResonance

@[expose] public section

/-! Four rational differential systems per orientation suffice. Each one works simultaneously on all patches satisfying its test. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)
variable {H : Family p}

variable {k : ChartType}

open Line (evaluate)
open Recovery (Cover)
variable {o : Point} {Y : Model o} {M : Law}

def Primary (Y : Model o) := Singular.singular Y ∧
  Singular.IsRound Y (Singular.principal Y) ∧ ¬ Singular.exceptional Y

def Nonsingular (Y : Model o) := Roots.coeff Y.U 0 0 ≠ Singular.pivot Y ^ 2 ∧
  Roots.tilt Y = 0 ∧ ¬ Roots.Resonance Y

def Defective (Y : Model o) :=
  ∃ z, Elliptic.Resonant Y z ∧ Elliptic.ev o (Elliptic.defect Y z) ≠ 0

def Test (Y : Model o) : Fin 4 → Prop :=
  ![Recovery.Injective Y,Primary Y,Nonsingular Y,Defective Y]

lemma uniform_primary (k : ChartType) :
    ∃ L : System87, ∀ R : Record k, Primary R.cover.model → Solves L R := by
  let J := {R : Record k // Primary R.cover.model}
  let r : J → Record k := Subtype.val
  have hr := (state_visible (gather r)).le (show 3 ≤ 4 by decide)
  have hs := singular_sound hr (fun x => x.property.2.1) (fun x => x.property.1)
    (fun x => x.property.2.2)
  obtain ⟨L,hL⟩ := uniform (closed_of_sound hs)
  exact ⟨L,fun R h => hL ⟨R,h⟩⟩

lemma uniform_nonsingular (k : ChartType) :
    ∃ L : System87, ∀ R : Record k, Nonsingular R.cover.model → Solves L R := by
  let J := {R : Record k // Nonsingular R.cover.model}
  let r : J → Record k := Subtype.val
  have hr := (state_visible (gather r)).le (show 3 ≤ 4 by decide)
  have hs := real_sound hr (fun x => x.property.1) (.inl (fun x => x.property.2.1))
    (fun x => x.property.2.2)
  obtain ⟨L,hL⟩ := uniform (closed_of_sound hs)
  exact ⟨L,fun R h => hL ⟨R,h⟩⟩

lemma uniform_defective (k : ChartType) :
    ∃ L : System87, ∀ R : Record k, Defective R.cover.model → Solves L R := by
  let J := {R : Record k // Defective R.cover.model}
  let r : J → Record k := Subtype.val
  have hr := (state_visible (gather r)).le (show 3 ≤ 4 by decide)
  have h : ∀ x : J, Defective (r x).cover.model := fun x => x.property
  unfold Defective at h
  choose Z hz hd using h
  have hZ : Branches (gather r).X Z := ⟨hz,hd⟩
  obtain ⟨L,hL⟩ := uniform (closed_of_sound (hZ.sound hr))
  exact ⟨L,fun R h => hL ⟨R,h⟩⟩

theorem uniform_four (k : ChartType) :
    ∃ L : Fin 4 → System87, ∀ R : Record k, ∀ i, Test R.cover.model i → Solves (L i) R := by
  obtain ⟨A,ha⟩ := uniform_gate k
  obtain ⟨B,hb⟩ := uniform_primary k
  obtain ⟨C,hc⟩ := uniform_nonsingular k
  obtain ⟨D,hd⟩ := uniform_defective k
  refine ⟨![A,B,C,D],fun R i => ?_⟩
  fin_cases i
  · exact ha R
  · exact hb R
  · exact hc R
  exact hd R

end Heat.Helmholtz.Rational
