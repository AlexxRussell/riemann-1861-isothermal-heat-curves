module

public import Heat.Helmholtz.RationalSpatial

@[expose] public section

/-! Use the Gram determinant to invert the chain rule, uniformly in the marked charts. -/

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

lemma Collection.regular (X : Collection p) :
    Good (readAt p) (gram X.a X.a * gram X.b X.b - gram X.a X.b * gram X.b X.a) := by
  have hh := X.good
  rw [normal,cross_dot_cross] at hh
  exact hh

lemma pull_row (ha : Jet s (n+1) X.a) (hb : Jet s (n+1) X.b)
    (h : ∀ i, Jet s n (f*d i X.a+g*d i X.b)) : Jet s n f ∧ Jet s n g := by
  have hh {q : Batch p} (hq : Jet s (n+1) q) : Jet s n (f*gram q X.a + g*gram q X.b) := by
    convert Jet.sum (fun i => (h i).mul (hq.lower i)) using 1
    simp only [gram,vector,dotProduct,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have aa := ha.gram ha
  have ab := ha.gram hb
  have ba := hb.gram ha
  have bb := hb.gram hb
  have hd := (aa.mul bb).sub (ab.mul ba)
  constructor
  · apply hd.cancel X.regular
    convert (bb.mul (hh ha)).sub (ab.mul (hh hb)) using 1
    ring
  apply hd.cancel X.regular
  convert (aa.mul (hh hb)).sub (ba.mul (hh ha)) using 1
  ring

end Heat.Helmholtz.Rational
