module

public import Heat.Helmholtz.RealizeCharacter

@[expose] public section

/-! A polynomial subring of a product of germ rings, with the restricted coordinate derivations. -/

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

def algebra (s : I → Batch p) : Subring (Batch p) := (applyAt s).range

lemma coord (s : I → Batch p) (j : I) : s j ∈ algebra s :=
  ⟨MvPolynomial.X j,applyAt_X s j⟩

def gen (s : I → Batch p) (j : I) : algebra s := ⟨s j,coord s j⟩

lemma gen_apply (s : I → Batch p) (q : Poly I) :
    (applyAt (gen s) q : Batch p) = applyAt s q :=
  map_applyAt (algebra s).subtype (gen s) q

lemma generated (s : I → Batch p) : Generates (gen s) := by
  intro a
  obtain ⟨q,hq⟩ := a.property
  exact ⟨q,Subtype.ext ((gen_apply s q).trans hq)⟩

def Invariant (s : I → Batch p) :=
  ∀ i f, f ∈ algebra s → d i f ∈ algebra s

def Invariant.space (h : Invariant s) (χ : algebra s →+* ℝ) : Space (algebra s) where
  χ := χ
  D := fun i => {
    toFun := fun a => ⟨d i a.val,h i _ a.property⟩
    map_zero' := Subtype.ext (d_zero _ i)
    map_add' := fun a b => Subtype.ext (d_add i a.val b.val) }
  mul := fun i a b => Subtype.ext (d_mul i a.val b.val)
  commute := fun i j a => Subtype.ext (d_comm i j a.val)

lemma Invariant.image [Fintype I] (h : Invariant s) (o : Point) {x : I → ℝ}
    (hx : Compatible (gen s) x) :
    ∃ φ : algebra s →+* germs o, (∀ j, evaluate o (φ (gen s j)) = x j) ∧
      ∀ (i : Fin 3) (a : algebra s),
        Line.grad (φ a) i = φ ⟨d i a.val,h i _ a.property⟩ := by
  obtain ⟨χ,hχ⟩ := hx.lift (generated s)
  obtain ⟨φ,hφ,_⟩ := (generated s).realize (h.space χ) o
  exact ⟨φ,fun j => (hφ.value _).trans (hχ j),hφ.deriv⟩

end Realize

end Heat.Helmholtz.Rational
