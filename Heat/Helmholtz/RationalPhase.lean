module

public import Heat.Helmholtz.RationalFrame

@[expose] public section

/-! Recover the phase as a quotient of Hessian components, then differentiate its square to avoid third spatial derivatives. -/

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

lemma Branches.diag (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 0 (im Z) (fun x => Elliptic.diag (X.model x) (Z x)) := by
  have hw := (h.scale r).le (show 0 ≤ 2 by decide)
  have ha := (h.area r).le (show 0 ≤ 1 by decide)
  simp only [Elliptic.diag,sq]
  exact (((h.gap r).le (by decide)).mul
    ((h.form r (h.pv r) (h.pv r)).sub (((h.rad r).le (by decide)).mul
      (h.form r (h.tv r) (h.tv r)) hw)) hw).add
      ((ha.mul ha hw).mul ((h.dz r).le (by decide)) hw)

lemma Branches.off (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 0 (im Z) (fun x => Elliptic.off (X.model x) (Z x)) :=
  ((h.gap r).le (by decide)).mul
    ((h.form r (h.pv r) (h.tv r)).add (h.form r (h.tv r) (h.pv r)))
    ((h.scale r).le (by decide))

lemma Branches.phase (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 1 (im Z) (fun x => Elliptic.phase (X.model x) (Z x)) := by
  have h₀ : RegularQ (fun x => Elliptic.off (X.model x) (Z x)) :=
    fun x => ((h.resonant x).shear.map (ev (p x))).ne_zero
  have hp := h.off r
  apply Clear.root _ ((h.scale r).le (by decide))
  · exact fun x => (((h.resonant x).phase_unit (X.system x)).map (ev (p x))).ne_zero
  · convert ((h.rad r).le (show 1 ≤ 2 by decide)).neg using 1
    funext x
    exact (sq _).symm.trans (h.resonant x).phase_sq
  apply hp.cancel ((h.scale r).le (by decide)) h₀
  convert (h.diag r).neg using 1
  funext x
  exact (h.resonant x).phase_eq

lemma Branches.ray (h : Branches X Z) (r : Visible s 3 X) :
    CFrame s 1 (im Z) (fun x => Elliptic.ray (X.model x) (Z x)) :=
  (h.pv r).add ((h.tv r).smul (h.phase r) ((h.scale r).le (by decide)))

end Heat.Helmholtz.Rational
