module

public import Heat.Helmholtz.RationalRoot

@[expose] public section

/-! The coefficient tests are readable through order two. Only three label derivatives occur. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

open Elliptic (Q emb G ev)

variable {w : Batch p} {F G' T : ComplexBatch p} {X : Collection p}

variable {L M : ∀ x, Elliptic.V (p x)} {Z : ComplexBatch p}

lemma Visible.coefficient {F : ℕ → ℕ → Batch p} (r : Visible s 3 X)
    (hf : Chart X.a X.b F) (hF : Prefix s 3 F) (l m : ℕ) (e : l+m ≤ 1) (w : Batch p) :
    Clear s 2 w (fun x => emb (p x) (F l m x)) :=
  Clear.embed w (hf.jet r.left r.right hF l m (by omega))

lemma Branches.rad (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.rad (X.model x) (Z x)) :=
  (r.coefficient X.chartC r.C 0 0 (by decide) _).add
    ((Clear.two.mul (h.root r) (h.scale r)).mul
      (r.coefficient X.chartD r.D 0 0 (by decide) _) (h.scale r))

lemma Branches.coefA (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.coefA (X.model x) (Z x)) :=
  (r.coefficient X.chartU r.U 1 0 (by decide) _).add
    ((Clear.two.mul (h.root r) (h.scale r)).mul
      (r.coefficient X.chartV r.V 1 0 (by decide) _) (h.scale r))

lemma Branches.coefB (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.coefB (X.model x) (Z x)) :=
  (r.coefficient X.chartU r.U 0 1 (by decide) _).add
    ((Clear.two.mul (h.root r) (h.scale r)).mul
      (r.coefficient X.chartV r.V 0 1 (by decide) _) (h.scale r))

lemma Branches.scaleA (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.scaleA (X.model x) (Z x)) :=
  (r.coefficient X.chartC r.C 1 0 (by decide) _).add
    ((Clear.two.mul (h.root r) (h.scale r)).mul
      (r.coefficient X.chartD r.D 1 0 (by decide) _) (h.scale r))

lemma Branches.scaleB (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.scaleB (X.model x) (Z x)) :=
  (r.coefficient X.chartC r.C 0 1 (by decide) _).add
    ((Clear.two.mul (h.root r) (h.scale r)).mul
      (r.coefficient X.chartD r.D 0 1 (by decide) _) (h.scale r))

lemma Branches.gap (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.gap (X.model x) (Z x)) :=
  Clear.two.mul ((h.root r).add (r.coefficient X.chartV r.V 0 0 (by decide) _)) (h.scale r)

lemma Branches.dz (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.dz (X.model x) (Z x)) :=
  ((h.root r).mul (h.coefA r) (h.scale r)).sub (h.coefB r)

lemma Branches.denom (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.denom (X.model x) (Z x)) :=
  (Clear.two.mul (h.rad r) (h.scale r)).mul (h.gap r) (h.scale r)

lemma Branches.torsion (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.torsion (X.model x) (Z x)) := by
  have hw := h.scale r
  exact (((Clear.two.mul (h.rad r) hw).mul (h.coefA r) hw)).sub
    (((h.gap r).mul ((h.scaleB r).sub ((h.root r).mul (h.scaleA r) hw)) hw).add
      ((Clear.two.mul (r.coefficient X.chartD r.D 0 0 (by decide) _) hw).mul (h.dz r) hw))

lemma Branches.defect_jet (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 2 (im Z) (fun x => Elliptic.defect (X.model x) (Z x)) := by
  have hd : RegularQ (fun x => Elliptic.denom (X.model x) (Z x)) :=
    fun x => (((h.resonant x).denom_unit (X.system x)).map (ev (p x))).ne_zero
  apply (h.denom r).cancel (h.scale r) hd
  convert h.torsion r using 1
  funext x
  exact (h.resonant x).defect_eq (X.system x)

end Heat.Helmholtz.Rational
