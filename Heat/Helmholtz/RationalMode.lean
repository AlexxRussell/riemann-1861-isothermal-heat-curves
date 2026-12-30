module

public import Heat.Helmholtz.RationalPivot

@[expose] public section

/-! Differentiated profile coordinates close over the same state, without increasing the spatial order. -/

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

variable {σ : Ω → ℝ}

lemma Marked.cubic (h : Marked s X F σ) (m : Mode X F σ) (r : Visible s 4 X) :
    Prefix s 3 F := by
  have hf := h.prefix m r
  have ha := r.left.down
  have hb := r.right.down
  have ht := m.chart.tracked r.left r.right hf
  have hC := (X.chartC.jet ha hb r.C 0 0 (by decide))
  have hD := (X.chartD.jet ha hb r.D 0 0 (by decide))
  have hU := (X.chartU.jet ha hb r.U 0 0 (by decide))
  have hV := (X.chartV.jet ha hb r.V 0 0 (by decide))
  refine r.cubic hf ((ht.contracts hC hD Jet.zero).extract ha hb ?_)
    ((ht.contracts hU hV Jet.one).extract ha hb ?_)
  · rw [m.pencil.1]
    have hn := m.chart.jet ha hb hf
    exact ((Jet.fixed h.rate (d_const _ _) _).mul (hn 0 0 (by decide))).sub
      (((hn 1 0 (by decide)).mul (r.lapA ha hb)).add ((hn 0 1 (by decide)).mul (r.lapB ha hb)))
  rw [m.pencil.2]
  exact Jet.zero

lemma Marked.jet (h : Marked s X F σ) (m : Mode X F σ) (r : Visible s 4 X) :
    Jet s 1 (F 0 0) ∧ Jet s 1 (F 1 0) ∧ Jet s 1 (F 0 1) ∧ Jet s 1 (pivot X F) := by
  have ha := r.left.down
  have hb := r.right.down
  have hn := m.chart.jet ha hb (h.cubic m r)
  exact ⟨hn 0 0 (by decide),hn 1 0 (by decide),hn 0 1 (by decide),
    ((Jet.two.mul (X.chartD.jet ha hb r.D 0 0 (by decide))).mul (hn 2 0 (by decide))).sub
      ((X.chartC.jet ha hb r.C 0 0 (by decide)).mul (hn 1 1 (by decide)))⟩

end Heat.Helmholtz.Rational
