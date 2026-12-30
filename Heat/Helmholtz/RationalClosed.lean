module

public import Heat.Helmholtz.RationalTangent

@[expose] public section

/-! The state satisfies a rational first-order system with a common formula on every chart in the family. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)
variable {H : Family p}

def Closed (H : Family p) := ∀ j, Jet (state H) 1 (state H j)

lemma Closed.access (h : Closed H) {f : Batch p}
    (hf : Known (readAt p) (state H) f) (i : Fin 3) :
    Known (readAt p) (state H) (d i f) := by
  let E : Fin 3 → Batch p := Pi.single i 1
  have he (g : Batch p) : walk E g = d i g := by simp only [walk,E,single_one_dotProduct,vector]
  have ht : Tangent (state H) E := fun j => by rw [he];exact (h j).lower i
  rw [←he]
  exact hf.walk_of ht

lemma Closed.jet (h : Closed H) {f : Batch p} (hf : Known (readAt p) (state H) f)
    (n : ℕ) : Jet (state H) n f := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact Jet.up hf fun i => ih (h.access hf i)

theorem closed_of_third (ha : Jet (state H) 3 H.X.a) (hb : Jet (state H) 3 H.X.b) :
    Closed H := by
  have h := (state_visible H).upgrade (state_tangent ha hb) ha hb
  rintro (i|⟨b,q⟩|⟨i,e⟩|i)
  · apply Jet.fixed (Known.coord (s:=state H) (.inl i))
    fin_cases i <;> exact d_const _ _
  · exact position_jet H ha hb b q
  · have ht : Prefix (state H) 5 (tables H i) := by
      fin_cases i
      · exact h.C
      · exact h.D
      · exact h.U
      exact h.V
    exact (chart_table H i).jet h.left.down h.right.down ht e.1.1.val e.1.2.val
      (Nat.succ_le_succ e.property)
  exact mode_jet H i

theorem closed_of_gate (hi : ∀ x, Recovery.Injective (H.X.model x)) : Closed H := by
  obtain ⟨ha,hb⟩ := ((state_visible H).le (show 3 ≤ 4 by decide)).third hi
  exact closed_of_third ha hb

end Heat.Helmholtz.Rational
