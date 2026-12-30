module

public import Heat.Helmholtz.MixedWaveState

@[expose] public section

/-! Jet bounds for the unperturbed terms. -/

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

lemma knownEta (D : Bundle p) (n : ℕ) : Jet (state D) n (eta D) :=
  (knownLabel _ _ _).mul ((knownLabel _ _ _).sub (knownLabel _ _ _))

lemma knownTrace (D : Bundle p) : Jet (state D) 2 (lap D.R) := by
  rw [D.drift]
  exact ((knownLabel _ _ _).mul (knownR _).down).add ((knownEta _ _).mul (knownB _))

lemma knownLapB (D : Bundle p) : Jet (state D) 2 (lap D.B) := by
  rw [D.eigen]
  exact (knownLabel _ _ _).mul (knownB _)

lemma knownRow (D : Bundle p) {m n : ℕ} (h : m ≤ 2) (hn : n + m ≤ 3) (a : Fin (n+1)) :
    Jet (state D) m (row D n a) :=
  D.chart.jet ((knownR _).down.le h) ((knownB _).le h) (knownW D) _ _ (by omega)

lemma knownPart (D : Bundle p) (l r : ℕ) {m : ℕ} (h : m ≤ 2) (hn : l+r+m ≤ 3) :
    Jet (state D) m (D.W l r) :=
  D.chart.jet ((knownR _).down.le h) ((knownB _).le h) (knownW D) _ _ hn

abbrev Ports := Extended Slot (Fin 5)

abbrev Space (D : Bundle p) (x) := SpacePlus (state D) (row D 4) x

abbrev Face (D : Bundle p) (x : Ω) (v : Ports → ℝ) :=
  Lead (readAt p) (state D) (augmented (state D) (row D 4)) x v

abbrev idx (j k l : Axis) : Slot := spatial (slot ![l,k,j] le_rfl)
abbrev idxB (j k : Axis) : Slot := right (slot ![k,j] le_rfl)

def tensor (v : Ports → ℝ) : Fourth := fun i j k l => v (.inl (i,idx j k l))
def cube (v : Ports → ℝ) : Cubic := fun i j k => v (.inl (i,idxB j k))
def top (v : Ports → ℝ) : Fin 5 → ℝ := fun a => v (.inr a)

lemma fourth (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j k l) :
    Face D x v (d i (d j (d k (d l D.R)))) (tensor v i j k l) :=
  Lead.variable (u:=augmented (state D) (row D 4)) (.inl (i,idx j k l))

lemma third (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j k) :
    Face D x v (d i (d j (d k D.B))) (cube v i j k) :=
  Lead.variable (u:=augmented (state D) (row D 4)) (.inl (i,idxB j k))

lemma top_lead (D : Bundle p) (x : Ω) (v : Ports → ℝ) (a) :
    Face D x v (row D 4 a) (top v a) :=
  Lead.variable (u:=augmented (state D) (row D 4)) (.inr a)

end MixedWave

end Heat.Helmholtz.Rational
