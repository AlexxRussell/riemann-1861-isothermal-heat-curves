module

public import Heat.Helmholtz.RealizeInvariant

@[expose] public section

/-! Adjoin the reciprocal denominators as determined coordinates. This produces a finite differential ring with no free auxiliary entries. -/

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

variable {K : Type} {L : SystemN K} {u : K → Batch p}

abbrev Augment (K : Type) := K ⊕ (Fin 3 × K)
abbrev Ext := Augment Index

def extend {R : Type*} [CommRing R] (L : SystemN K) (u : K → R) : Augment K → R
  | .inl j => u j
  | .inr (i,j) => Ring.inverse (applyAt u (L.den i j))

def Graph (L : SystemN K) (u : K → Batch p) :=
  ∀ i j, Good (readAt p) (applyAt u (L.den i j)) ∧
    applyAt u (L.den i j)*d i (u j) = applyAt u (L.num i j)

lemma unit_of_good (h : Good (readAt p) f) : IsUnit f := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨fun x => Ring.inverse (f x),?_⟩
  funext x
  exact Ring.mul_inverse_cancel _ (Recovery.unit (u:=f x) (h x))

lemma Graph.inverse (h : Graph L u) (i : Fin 3) (j : K) :
    applyAt u (L.den i j)*extend L u (.inr (i,j)) = 1 :=
  Ring.mul_inverse_cancel _ (unit_of_good (h i j).1)

lemma Graph.invariant (h : Graph L u) : Invariant (extend L u) := by
  let A := algebra (extend L u)
  have hu (j : K) : u j ∈ A := coord (extend L u) (.inl j)
  have hd (i : Fin 3) (j : K) : d i (u j) ∈ A := by
    have he : d i (u j) = extend L u (.inr (i,j))*applyAt u (L.num i j) := by
      rw [←(h i j).2,←mul_assoc,mul_comm _ (applyAt u (L.den i j)),h.inverse,one_mul]
    rw [he]
    exact A.mul_mem (coord _ _) (polynomial_mem A hu _)
  apply invariant_of
  rintro i (j|⟨k,j⟩)
  · exact hd i j
  exact inverse_grad (h.inverse k j) (coord _ _) (derivative_mem A hu (hd i) _)

lemma graph_of {L : System87} {k : Recovery.ChartType} {r : Ω → Record k} (h : ∀ x, Solves L (r x)) :
    Graph L (state (gather r)) := by
  intro i j
  constructor
  · intro x
    have he := (h x i j).1
    rw [←gather_apply r x] at he
    exact he
  funext x
  rw [Pi.mul_apply,d,gather_at,gather_apply,gather_apply]
  exact (h x i j).2

end Realize

end Heat.Helmholtz.Rational
