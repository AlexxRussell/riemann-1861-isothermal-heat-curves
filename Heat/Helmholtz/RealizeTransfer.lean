module

public import Heat.Helmholtz.RealizeRange

@[expose] public section

/-! Polynomial relations and all their differential consequences transfer from the family to the realized germ. -/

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

structure Transfer (s : I → Batch p) (o : Point) where
  invariant : Invariant s
  map : algebra s →+* germs o
  deriv : ∀ (i : Fin 3) (a : algebra s),
    Line.grad (map a) i = map ⟨d i a.val,invariant i _ a.property⟩

def Send (φ : Transfer s o) (f : Batch p) (a : germs o) :=
  ∃ h : f ∈ algebra s, φ.map ⟨f,h⟩ = a

variable {φ : Transfer s o} {a b : germs o}

lemma Send.coord (φ : Transfer s o) (j : I) : Send φ (s j) (φ.map (gen s j)) :=
  ⟨Realize.coord s j,rfl⟩

lemma Send.zero (φ : Transfer s o) : Send φ 0 0 :=
  ⟨(algebra s).zero_mem,map_zero _⟩

lemma Send.one (φ : Transfer s o) : Send φ 1 1 :=
  ⟨(algebra s).one_mem,map_one _⟩

lemma Send.eq (hf : Send φ f a) (hg : Send φ g b) (he : f = g) : a = b := by
  subst g
  obtain ⟨h,rfl⟩ := hf
  obtain ⟨_,rfl⟩ := hg
  rfl

lemma Send.add (hf : Send φ f a) (hg : Send φ g b) : Send φ (f+g) (a+b) := by
  obtain ⟨h,rfl⟩ := hf
  obtain ⟨k,rfl⟩ := hg
  exact ⟨(algebra s).add_mem h k,map_add φ.map ⟨f,h⟩ ⟨g,k⟩⟩

lemma Send.sub (hf : Send φ f a) (hg : Send φ g b) : Send φ (f-g) (a-b) := by
  obtain ⟨h,rfl⟩ := hf
  obtain ⟨k,rfl⟩ := hg
  exact ⟨(algebra s).sub_mem h k,map_sub φ.map ⟨f,h⟩ ⟨g,k⟩⟩

lemma Send.mul (hf : Send φ f a) (hg : Send φ g b) : Send φ (f*g) (a*b) := by
  obtain ⟨h,rfl⟩ := hf
  obtain ⟨k,rfl⟩ := hg
  exact ⟨(algebra s).mul_mem h k,map_mul φ.map ⟨f,h⟩ ⟨g,k⟩⟩

lemma Send.grad (hf : Send φ f a) (i : Fin 3) : Send φ (d i f) (Line.grad a i) := by
  obtain ⟨h,rfl⟩ := hf
  exact ⟨φ.invariant i _ h,(φ.deriv i ⟨f,h⟩).symm⟩

end Realize

end Heat.Helmholtz.Rational
