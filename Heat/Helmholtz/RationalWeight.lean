module

public import Heat.Helmholtz.RationalExtract

@[expose] public section

/-! Apply the leading chain rule after contracting the rows. This order only requires third jets of the metric coefficients. -/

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

lemma Jet.one : Jet s n 1 := Jet.fixed Known.one (d_one p) n

lemma Visible.extract_quad (h : Visible s 4 X) (ha : Jet s 4 X.a) (hb : Jet s 4 X.b)
    (hf : Chart X.a X.b F) (hg : Chart X.a X.b G)
    (hF : Prefix s 4 F) (hG : Prefix s 4 G) (he : Jet s 3 (quad X F G 0 0)) :
    Prefix s 3 (quad X F G) := by
  have h₁ := hf.tracked ha hb hF
  have h₂ := hg.tracked ha hb hG
  have hC := (X.chartC.jet ha hb h.C 0 0 (by decide)).down
  have hD := (X.chartD.jet ha hb h.D 0 0 (by decide)).down
  have hU := (X.chartU.jet ha hb h.U 0 0 (by decide)).down
  have hV := (X.chartV.jet ha hb h.V 0 0 (by decide)).down
  have ht := hb.gram hb
  have hq : Tracked s 2 X (quad X F G) := by
    rw [quad_eq]
    exact ((h₁.contracts hC hD Jet.zero).add
      (((h₁.contracts hU hV Jet.one).add (h₂.contracts hC hD Jet.zero)).smul ht)).add
      ((h₂.contracts hU hV Jet.one).smul (ht.mul ht))
  exact hq.extract ha.down hb.down he

end Heat.Helmholtz.Rational
