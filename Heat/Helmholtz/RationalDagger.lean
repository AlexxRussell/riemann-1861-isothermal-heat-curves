module

public import Heat.Helmholtz.RationalPhase

@[expose] public section

/-! Codazzi recovers the first spatial derivative of the last Hessian component projected onto the null ray. -/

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

lemma Branches.dagger (h : Branches X Z) (r : Visible s 3 X) :
    Clear s 1 (im Z) (fun x => Elliptic.hess (emb (p x) (X.model x).b)
      (Elliptic.ray (X.model x) (Z x)) (Elliptic.ray (X.model x) (Z x))) := by
  have hw := (h.scale r).le (show 1 ≤ 2 by decide)
  have hd := h.defect_jet r
  have h₁ := hd.le (show 1 ≤ 2 by decide)
  have hr := h.ray r
  have hb := hr.dot (h.gb r) hw
  have hv := hr.dot (hd.grad (h.scale r)) hw
  apply h₁.cancel hw h.defect
  convert ((hv.add ((h₁.mul h₁ hw).mul hb hw)).mul hb hw).neg using 1
  funext x
  have he := (h.resonant x).dagger (X.system x) ((h.resonant x).isRay (X.system x))
  rw [sq] at he
  exact eq_neg_of_add_eq_zero_left he

end Heat.Helmholtz.Rational
