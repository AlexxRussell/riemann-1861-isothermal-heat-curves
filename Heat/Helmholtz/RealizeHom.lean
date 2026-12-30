module

public import Heat.Helmholtz.RealizeSpec

@[expose] public section

/-! Analytic realization of any real point of a finitely generated differential ring with commuting coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

open Null (germs atPoint)
open Line (evaluate grad)
variable {o : Point} {F : Scalar} {f g : germs o}

lemma Generates.spec [Fintype I] (h : Generates s) (E : Space A) (a : A) (o : Point) :
    Spec E a (Null.atPoint (centered (h.radius E a) o).analyticAt) := by
  intro w
  rw [germ_word,Line.evaluate_at]
  let t : Word w.length := w.get
  have he : List.ofFn t = w := List.ofFn_get w
  have hh := (steps_axis (centered (h.radius E a) o).analyticAt t).trans
    (series_derivative (h.radius E a) o t)
  rw [he] at hh
  exact hh

structure Horizontal (E : Space A) (o : Point) (φ : A →+* germs o) : Prop where
  value : ∀ a, evaluate o (φ a) = E.χ a
  deriv : ∀ i a, Line.grad (φ a) i = φ (E.D i a)

lemma Horizontal.spec {φ : A →+* germs o} (h : Horizontal E o φ) (a : A) : Spec E a (φ a) := by
  intro w
  induction w generalizing a with
  | nil => exact h.value a
  | cons i w ih =>
    change evaluate o ((ringAt o).word w (Line.grad (φ a) i)) = E.χ (E.word w (E.D i a))
    rw [h.deriv]
    exact ih _

theorem Generates.realize [Fintype I] (h : Generates s) (E : Space A) (o : Point) :
    ∃! φ : A →+* germs o, Horizontal E o φ := by
  let F : A → germs o := fun a => Null.atPoint (centered (h.radius E a) o).analyticAt
  have hs : ∀ a, Spec E a (F a) := fun a => h.spec E a o
  let φ : A →+* germs o := {
    toFun := F
    map_one' := (hs 1).unique (by simpa using Spec.int E o 1)
    map_mul' := fun a b => (hs (a*b)).unique ((hs a).mul (hs b))
    map_zero' := (hs 0).unique (by simpa using Spec.int E o 0)
    map_add' := fun a b => (hs (a+b)).unique ((hs a).add (hs b)) }
  refine ⟨φ,⟨fun a => (hs a).value,fun i a => ((hs a).diff i).unique (hs _)⟩,?_⟩
  intro ψ hψ
  apply RingHom.ext
  intro a
  exact (hψ.spec a).unique (hs a)

end Realize

end Heat.Helmholtz.Rational
