module

public import Heat.Helmholtz.RationalDivide

@[expose] public section

/-! Isolate the highest spatial derivatives in both Gram equations and their differential consequences. -/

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

structure Principal (s : I → Batch p) (n : ℕ) (X : Collection p) (f g : Batch p) : Prop where
  left : Jet s n (gram X.a f - X.U 0 0 * gram X.b g)
  right : Jet s n (gram X.a g + gram X.b f - 2*X.V 0 0*gram X.b g)

lemma gram_symm (f g : Batch p) : gram f g = gram g f := dotProduct_comm _ _

lemma Visible.principal (h : Visible s (n+1) X) (ha : Jet s (n+1) X.a)
    (hb : Jet s (n+1) X.b) (i : Fin 3) : Principal s n X (d i X.a) (d i X.b) := by
  have dC := (X.chartC.jet ha hb h.C 0 0 (by omega)).lower i
  have dD := (X.chartD.jet ha hb h.D 0 0 (by omega)).lower i
  have dU := (X.chartU.jet ha hb h.U 0 0 (by omega)).lower i
  have dV := (X.chartV.jet ha hb h.V 0 0 (by omega)).lower i
  constructor
  · apply Jet.half
    have ht := congrArg (d i) X.square
    rw [d_square,d_add,d_mul,d_square] at ht
    convert dC.add ((hb.gram hb).mul dU) using 1
    linear_combination ht
  have ht := congrArg (d i) X.mixed
  rw [d_gram,d_add,d_mul,d_square,gram_symm (d i X.a)] at ht
  convert dD.add ((hb.gram hb).mul dV) using 1
  linear_combination ht

lemma Visible.le (h : Visible s n X) (hk : k ≤ n) : Visible s k X :=
  ⟨h.left,h.right,h.aa,h.ab,h.ba,h.bb,
    fun l r e => h.C l r (le_trans e hk),fun l r e => h.D l r (le_trans e hk),
    fun l r e => h.U l r (le_trans e hk),fun l r e => h.V l r (le_trans e hk)⟩

lemma Principal.lower (hp : Principal s (n+1) X f g) (h : Visible s (n+1) X)
    (ha : Jet s (n+2) X.a) (hb : Jet s (n+2) X.b)
    (hf : Jet s (n+1) f) (hg : Jet s (n+1) g) (i : Fin 3) :
    Principal s n X (d i f) (d i g) := by
  have hU := X.chartU.jet ha.down hb.down h.U 0 0 (by omega)
  have hV := X.chartV.jet ha.down hb.down h.V 0 0 (by omega)
  constructor
  · have ht := hp.left.lower i
    rw [d_sub,d_mul,d_gram,d_gram] at ht
    convert ((ht.sub ((ha.lower i).gram hf)).add
      ((hU.lower i).mul (hb.down.gram hg))).add (hU.down.mul ((hb.lower i).gram hg)) using 1
    ring
  have ht := hp.right.lower i
  rw [d_sub,d_add,d_mul,d_gram,d_gram,d_gram] at ht
  have hv := Jet.two.mul hV
  convert (((ht.sub ((ha.lower i).gram hg)).sub ((hb.lower i).gram hf)).add
    ((hv.lower i).mul (hb.down.gram hg))).add (hv.down.mul ((hb.lower i).gram hg)) using 1
  ring

end Heat.Helmholtz.Rational
