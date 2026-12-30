module

public import Heat.Helmholtz.RationalTable

@[expose] public section

/-! Once the third spatial jet is readable, every state coordinate is stable under the normal derivative. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)
variable {H : Family p}

lemma position_jet (H : Family p) (ha : Jet (state H) 3 H.X.a) (hb : Jet (state H) 3 H.X.b)
    (b : Bool) (q : Position) : Jet (state H) 1 (position (component H b) q) := by
  have h : Jet (state H) 3 (component H b) := by cases b; exact ha; exact hb
  rcases q with _|i|e
  · exact h.down.down
  · exact (h.lower i).down
  exact (h.lower e.1.2).lower e.1.1

lemma mode_jet (H : Family p) (i : Fin 4) : Jet (state H) 1 (mode H i) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := (state_marked H).jet H.mode (state_visible H)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  exact h₃

lemma chart_table (H : Family p) (i : Fin 4) :
    Chart H.X.a H.X.b (tables H i) := by
  fin_cases i
  · exact H.X.chartC
  · exact H.X.chartD
  · exact H.X.chartU
  exact H.X.chartV

lemma state_tangent (ha : Jet (state H) 3 H.X.a) (hb : Jet (state H) 3 H.X.b) :
    Tangent (state H) (normal H.X) := by
  have ht {f : Batch p} (hf : Jet (state H) 1 f) : Known (readAt p) (state H)
      (walk (normal H.X) f) := Known.dot (state_visible H).normal hf.vector
  rintro (i|⟨b,q⟩|⟨i,e⟩|i)
  · have hz (μ : Ω → ℝ) : Known (readAt p) (state H) (walk (normal H.X) (const p μ)) :=
      by rw [walk_const];exact Known.zero
    fin_cases i
    · exact hz H.μ
    · exact hz H.ν
    exact hz H.σ
  · exact ht (position_jet H ha hb b q)
  · have he := (chart_table H i).fixed e.1.1.val e.1.2.val
    exact (show Known (readAt p) (state H)
      (walk (normal H.X) (tables H i e.1.1.val e.1.2.val)) by rw [he];exact Known.zero)
  exact ht (mode_jet H i)

end Heat.Helmholtz.Rational
