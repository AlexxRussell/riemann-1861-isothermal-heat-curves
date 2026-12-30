module

public import Heat.Helmholtz.RealizeData

@[expose] public section

/-! The open conditions at a real marked value involve only the initial gradient, Hessian and intercept entries. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

def vertical (a b : germs o) (f : germs o) :=
  Umbilic.walk (Line.grad a ⨯₃ Line.grad b) f

def height (y : Index → ℝ) :=
  2*Singular.bil (second y true) (first y false ⨯₃ first y true) (first y true)

def result (y : Index → ℝ) := row y 0 ^ 2 - 4*row y 0*row y 1*row y 3 + 4*row y 1 ^ 2*row y 2

def Regular (y : Index → ℝ) := height y ≠ 0 ∧ 0 < result y

def Mark (t : Index → germs o) (y : Index → ℝ) := ∀ j, evaluate o (t j) = y j

structure Spatial (t : Index → germs o) : Prop where
  grad : ∀ b i, Line.grad (base t b) i = first t b i
  hess : ∀ b i j, Line.grad (Line.grad (base t b) j) i = second t b i j

lemma Represents.spatial (h : Represents φ H t) : Spatial t :=
  ⟨h.gradient,h.hessian⟩

lemma actual_spatial (R : Record k) : Spatial R.entries := by
  constructor
  · intro b i
    rfl
  intro b i j
  rw [second]
  rcases le_total i j with e|e
  · simp only [min_eq_left e,max_eq_right e]
    rfl
  simp only [min_eq_right e,max_eq_left e]
  exact Null.comm _ _ _

lemma Spatial.height_eq (h : Spatial t) (hm : Mark t y) :
    evaluate o (vertical (base t false) (base t true) (Umbilic.speed (base t true))) = height y := by
  have h₁ (b : Bool) : Singular.seed (Line.grad (base t b)) = first y b :=
    funext fun i => (congrArg (evaluate o) (h.grad b i)).trans (hm _)
  have h₂ : Singular.derivative (Line.grad (base t true)) = second y true :=
    funext fun i => funext fun j => (congrArg (evaluate o) (h.hess true i j)).trans (hm _)
  rw [vertical,Umbilic.speed_diff,map_mul,map_ofNat,Singular.eval_H,Singular.seed_cross,h₁,h₁,h₂]
  rfl

lemma actual_regular (R : Record k) : Regular (values R) := by
  constructor
  · rw [←(actual_spatial R).height_eq (show Mark R.entries (values R) from fun _ => rfl)]
    exact (R.cover.system.rate.map (evaluate R.point)).ne_zero
  change 0 < evaluate R.point (R.cover.model.C 0 0)^2 -
    4*evaluate R.point (R.cover.model.C 0 0)*evaluate R.point (R.cover.model.D 0 0)*
      evaluate R.point (R.cover.model.V 0 0) +
    4*evaluate R.point (R.cover.model.D 0 0)^2*evaluate R.point (R.cover.model.U 0 0)
  simp only [Recovery.Patch.model,Recovery.chart,Recovery.table_at,Line.evaluate_at]
  exact R.cover.ordinary.positive

end Realize

end Heat.Helmholtz.Rational
