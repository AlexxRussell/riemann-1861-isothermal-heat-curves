module

public import Heat.Helmholtz.RaySteady

@[expose] public section

/-! A leading variation with a rational zeroth-order term, including the zero-order boundary. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}


structure Disc (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (n : ℕ) (f : Batch p) : Prop where
  base : Known (readAt p) s f
  same : Steady s u x v n f

lemma Disc.of_jet (h : Jet s n f) : Disc s u x v n f := ⟨h.base, silent h⟩

lemma Disc.pos (h : Steady s u x v (n+1) f) : Disc s u x v (n+1) f :=
  ⟨h.jet.base,h⟩

lemma Disc.grad (h : Disc s u x v (n+2) f) (i : Fin 3) : Disc s u x v (n+1) (d i f) :=
  .pos (h.same.grad i)

lemma Disc.le (h : Disc s u x v n f) (he : m ≤ n) : Disc s u x v m f :=
  ⟨h.base,h.same.le he⟩

lemma Disc.add (h : Disc s u x v n f) (k : Disc s u x v n g) :
    Disc s u x v n (f+g) := ⟨h.base.add k.base,h.same.add k.same⟩

lemma Disc.sub (h : Disc s u x v n f) (k : Disc s u x v n g) :
    Disc s u x v n (f-g) := ⟨h.base.sub k.base,h.same.sub k.same⟩

lemma Disc.mul (h : Disc s u x v n f) (k : Disc s u x v n g) :
    Disc s u x v n (f*g) := by
  cases n with
  | zero => exact .of_jet (h.base.mul k.base)
  | succ n => exact .pos (h.same.mul k.same)

lemma Disc.cancel (h : Disc s u x v n f) (hr : Good (readAt p) f)
    (k : Disc s u x v n (f*g)) : Disc s u x v n g := by
  cases n with
  | zero => exact .of_jet (h.base.cancel hr k.base)
  | succ n => exact .pos (h.same.cancel hr k.same)

end Ray

end Heat.Helmholtz.Rational
