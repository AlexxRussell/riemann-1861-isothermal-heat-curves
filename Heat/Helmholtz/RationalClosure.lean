module

public import Heat.Helmholtz.RationalKoszul

@[expose] public section

/-! Uniform closure of the pair state. The third spatial jet and the tangent direction suffice. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

variable {F G : ℕ → ℕ → Batch p}

theorem Visible.upgrade (h : Visible s 4 X) (hv : Tangent s (Rational.normal X))
    (ha : Jet s 3 X.a) (hb : Jet s 3 X.b) : Visible s 5 X := by
  obtain ⟨hA,hB⟩ := h.fifth hv ha hb
  have hα := h.lapA hA.down hB.down
  have hβ := h.lapB hA.down hB.down
  have h₁ := hA.lap_gram hA hα hα
  have h₂ := hA.lap_gram hB hα hβ
  rw [X.square] at h₁
  rw [X.mixed] at h₂
  obtain ⟨hC,hU⟩ := h.koszul hv X.chartC X.chartU h.C h.U
    (h.contracted hA hB X.chartC X.chartU h.C h.U h₁)
  obtain ⟨hD,hV⟩ := h.koszul hv X.chartD X.chartV h.D h.V
    (h.contracted hA hB X.chartD X.chartV h.D h.V h₂)
  exact ⟨h.left,h.right,h.aa,h.ab,h.ba,h.bb,hC,hD,hU,hV⟩

end Heat.Helmholtz.Rational
