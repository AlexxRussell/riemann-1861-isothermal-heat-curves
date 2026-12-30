module

public import Heat.Helmholtz.RationalScalar

@[expose] public section

/-! The principal complex frame and all zeroth-order Hessian contractions are read from the state. -/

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

lemma Branches.ga (h : Branches X Z) (r : Visible s 3 X) :
    CFrame s 1 (im Z) (fun x => Elliptic.ga (X.model x)) :=
  (Clear.embed (im Z) r.left).grad (h.scale r)

lemma Branches.gb (h : Branches X Z) (r : Visible s 3 X) :
    CFrame s 1 (im Z) (fun x => Elliptic.gb (X.model x)) :=
  (Clear.embed (im Z) r.right).grad (h.scale r)

lemma Branches.nv (h : Branches X Z) (r : Visible s 3 X) :
    CFrame s 1 (im Z) (fun x => Elliptic.nv (X.model x) (Z x)) :=
  (h.ga r).add ((h.gb r).smul ((h.root r).le (by decide)) ((h.scale r).le (by decide)))

lemma Branches.tv (h : Branches X Z) (r : Visible s 3 X) :
    CFrame s 1 (im Z) (fun x => Elliptic.tv (X.model x) (Z x)) :=
  (h.nv r).cross (h.gb r) ((h.scale r).le (by decide))

lemma Branches.pv (h : Branches X Z) (r : Visible s 3 X) :
    CFrame s 1 (im Z) (fun x => Elliptic.pv (X.model x) (Z x)) := by
  have hw := (h.scale r).le (show 1 ≤ 2 by decide)
  exact ((h.gb r).smul ((h.rad r).le (by decide)) hw).sub
    ((h.nv r).smul ((h.nv r).dot (h.gb r) hw) hw)

lemma Branches.area (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 1 (im Z) (fun x => Elliptic.area (X.model x) (Z x)) :=
  (h.tv r).dot (h.tv r) ((h.scale r).le (by decide))

lemma Branches.form (h : Branches X Z) (r : Visible s 3 X)
    (hl : CFrame s 1 (im Z) L) (hm : CFrame s 1 (im Z) M) :
    Clear s 0 (im Z) (fun x => Elliptic.form (X.model x) (Z x) (L x) (M x)) := by
  have ha := hl.le (show 0 ≤ 1 by decide)
  have hb := hm.le (show 0 ≤ 1 by decide)
  have hw := h.scale r
  exact (ha.hess hb (Clear.embed _ r.left) hw).add
    (((h.root r).le (by decide)).mul (ha.hess hb (Clear.embed _ r.right) hw) (hw.le (by decide)))

end Heat.Helmholtz.Rational
