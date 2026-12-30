module

public import Heat.Helmholtz.RealizeAtlas

@[expose] public section

/-! Use the spatial and label coordinates as actual germ data at the new center. -/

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

section Coordinates

variable {R : Type*}

def rate (t : Index → R) (i : Fin 3) := t (.inl i)
def base (t : Index → R) (b : Bool) := t (.inr (.inl (b,.inl ())))
def first (t : Index → R) (b : Bool) (i : Fin 3) := t (.inr (.inl (b,.inr (.inl i))))
def second (t : Index → R) (b : Bool) (i j : Fin 3) :=
  t (.inr (.inl (b,.inr (.inr ⟨(min i j,max i j),min_le_max⟩))))
def entry (t : Index → R) (i : Fin 4) (l r : ℕ) (h : l+r ≤ 4) :=
  t (.inr (.inr (.inl (i,⟨(⟨l,by omega⟩,⟨r,by omega⟩),h⟩))))
def row (t : Index → R) (i : Fin 4) := entry t i 0 0 (by decide)
def modeAt (t : Index → R) (i : Fin 4) := t (.inr (.inr (.inr i)))

end Coordinates

def Represents (φ : Transfer s o) (H : Family p) (t : Index → germs o) :=
  ∀ j, Send φ (state H j) (t j)

lemma Represents.left (h : Represents φ H t) : Send φ H.X.a (base t false) :=
  h (.inr (.inl (false,.inl ())))

lemma Represents.right (h : Represents φ H t) : Send φ H.X.b (base t true) :=
  h (.inr (.inl (true,.inl ())))

lemma Represents.complete (h : Represents φ H t) : Send φ (H.F 0 0) (modeAt t 0) :=
  h (.inr (.inr (.inr 0)))

lemma Represents.table (h : Represents φ H t) (i : Fin 4) (l r : ℕ) (hl : l+r ≤ 4) :
    Send φ (tables H i l r) (entry t i l r hl) :=
  h (.inr (.inr (.inl (i,⟨(⟨l,by omega⟩,⟨r,by omega⟩),hl⟩))))

lemma Represents.label (h : Represents φ H t) (i : Fin 4) :
    Send φ (tables H i 0 0) (row t i) := h.table _ _ _ _

lemma Represents.gradient (h : Represents φ H t) (b : Bool) (i : Fin 3) :
    Line.grad (base t b) i = first t b i :=
  ((show Send φ (component H b) (base t b) from h (.inr (.inl (b,.inl ())))).grad i).eq
    (h (.inr (.inl (b,.inr (.inl i))))) rfl

lemma Represents.hessian (h : Represents φ H t) (b : Bool) (i j : Fin 3) :
    Line.grad (Line.grad (base t b) j) i = second t b i j := by
  have hh (e : Slots) :
      Line.grad (Line.grad (base t b) e.1.2) e.1.1 =
        t (.inr (.inl (b,.inr (.inr e)))) :=
    (((h (.inr (.inl (b,.inl ())))).grad e.1.2).grad e.1.1).eq
      (h (.inr (.inl (b,.inr (.inr e))))) rfl
  rw [second,←hh]
  rcases le_total i j with e|e
  · simp only [min_eq_left e,max_eq_right e]
  simp only [min_eq_right e,max_eq_left e]
  exact Null.comm _ _ _

end Realize

end Heat.Helmholtz.Rational
