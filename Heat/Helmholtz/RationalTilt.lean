module

public import Heat.Helmholtz.RationalSingular

@[expose] public section

/-! A real polynomial identity resolves either zero-shear root, without adjoining the characteristic roots. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {X : Collection p} {x : Ω} {v : ThirdIndex → ℝ} {y z : ℝ}
  {L M : Fin 3 → Batch p} {R S : Cube}

open Singular (seed bil)
variable {A B : ∀ x, Umbilic.Vec (p x)}

def FlatFamily (X : Collection p) := ∀ x, Roots.tilt (X.model x) = 0

lemma Visible.mixed (h : Visible s 3 X) (i : Fin 3)
    (hf : Cubic s (Rational.third X) x v f R) (hr : Harmonic R) :
    Shadow s X x v i
      (fun t => Umbilic.H (f t) (X.model t).field (Line.grad (X.model t).b))
      (Roots.mixed (X.model x) R i) := by
  have hb : Watch s (fun x => Line.grad ((X.model x).b)) := h.right.lower
  have hh := hf.shadow h.field hb i
  rw [Model.field,Singular.seed_cross] at hh
  rw [Roots.mixed,Singular.part_symm hr]
  exact hh

lemma Visible.tilt (h : Visible s 3 X) (hv : Probe (readAt p) s (Rational.third X) x v)
    (hf : FlatFamily X) (i : Fin 3) :
    (Line.evaluate (p x) (Roots.leanA (X.model x)) - Singular.pivot (X.model x) *
      Line.evaluate (p x) (Roots.leanB (X.model x))) * Roots.mixed (X.model x) (view v false) i +
    (Roots.coeff (X.model x).U 0 0 * Line.evaluate (p x) (Roots.leanB (X.model x)) -
      Singular.pivot (X.model x) * Line.evaluate (p x) (Roots.leanA (X.model x))) *
      Roots.mixed (X.model x) (view v true) i = 0 := by
  have ha := h.mixed i (h.first_probe x v) (h.kernel hv).first
  have hb := h.mixed i (h.last_probe x v) (h.kernel hv).last
  have ht := Jet.two.mul (X.chartV.jet h.left.down h.right.down h.V 0 0 (by decide))
  have hu := X.chartU.jet h.left.down h.right.down h.U 0 0 (by decide)
  have he := ((ha.sq.sub ((ha.mul hb).left ht)).add (hb.sq.left hu)).kill hv
    (funext fun t => by
      change Roots.leanA (X.model t)^2 - 2*(X.model t).V 0 0 *
        (Roots.leanA (X.model t)*Roots.leanB (X.model t)) +
        (X.model t).U 0 0*Roots.leanB (X.model t)^2 = 0
      rw [←mul_assoc]
      exact hf t)
  rw [map_mul,map_ofNat] at he
  let α := fun t => Roots.leanA (X.model t)
  let β := fun t => Roots.leanB (X.model t)
  change (readAt p x α-readAt p x (X.V 0 0)*readAt p x β)*_ +
    (readAt p x (X.U 0 0)*readAt p x β-readAt p x (X.V 0 0)*readAt p x α)*_ = 0
  simp only [α,β,Roots.leanA,Roots.leanB,Collection.a,Collection.b] at he ⊢
  linear_combination he/2

end Heat.Helmholtz.Rational
