module

public import Heat.Helmholtz.RayDisc

@[expose] public section

/-! Stationary complex quantities viewed as pairs of real rational functions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open ScalarJet (GA lift solid)
open Heat.Helmholtz.Invertible (Bin cd pd)
variable {Y Z T : ComplexBatch p}


structure Firm (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (n : ℕ) (Y : ComplexBatch p) : Prop where
  real : Disc s u x v n (re Y)
  imag : Disc s u x v n (im Y)

def raiseReal (f : Batch p) : ComplexBatch p := fun y => lift (p y) (f y)

def ii (p : Ω → Point) : ComplexBatch p := fun y => solid (p y) Complex.I

def partialC (i : Fin 3) (Y : ComplexBatch p) : ComplexBatch p := fun y => cd (axis i) (Y y)

lemma Firm.lift (h : Disc s u x v n f) : Firm s u x v n (raiseReal f) :=
  ⟨h, Disc.of_jet (Jet.zero (p:=p))⟩

lemma Firm.zero : Firm s u x v n 0 := ⟨Disc.of_jet (Jet.zero (p:=p)),Disc.of_jet (Jet.zero (p:=p))⟩

lemma Firm.one : Firm s u x v n 1 := ⟨Disc.of_jet (Jet.one (p:=p)),Disc.of_jet (Jet.zero (p:=p))⟩

lemma Firm.unitI : Firm s u x v n (ii p) := by
  have he : re (ii p) = 0 := by funext y;simp [re,ii,ScalarJet.solid]
  have hh : im (ii p) = 1 := by funext y;simp [im,ii,ScalarJet.solid]
  constructor
  · rw [he];exact .of_jet Jet.zero
  rw [hh];exact .of_jet Jet.one

lemma Firm.add (h : Firm s u x v n Y) (k : Firm s u x v n Z) :
    Firm s u x v n (Y+Z) := ⟨h.real.add k.real,h.imag.add k.imag⟩

lemma Firm.sub (h : Firm s u x v n Y) (k : Firm s u x v n Z) :
    Firm s u x v n (Y-Z) := ⟨h.real.sub k.real,h.imag.sub k.imag⟩

lemma Firm.neg (h : Firm s u x v n Y) :
    Firm s u x v n (-Y) := by simpa only [zero_sub] using Firm.zero.sub h

lemma Firm.mul (h : Firm s u x v n Y) (k : Firm s u x v n Z) :
    Firm s u x v n (Y*Z) := by
  constructor
  · rw [re_mul];exact (h.real.mul k.real).sub (h.imag.mul k.imag)
  rw [im_mul];exact (h.real.mul k.imag).add (h.imag.mul k.real)

lemma Firm.le (h : Firm s u x v n Y) (he : m ≤ n) : Firm s u x v m Y :=
  ⟨h.real.le he,h.imag.le he⟩

lemma Firm.grad (h : Firm s u x v (n+2) Y) (i : Fin 3) :
    Firm s u x v (n+1) (partialC i Y) := ⟨h.real.grad i,h.imag.grad i⟩

lemma Firm.cancel (h : Firm s u x v n Y) (hr : RegularQ Y)
    (k : Firm s u x v n (Y*Z)) : Firm s u x v n Z := by
  have ht := (h.real.mul h.real).add (h.imag.mul h.imag)
  constructor
  · apply ht.cancel hr.norm
    convert (h.real.mul k.real).add (h.imag.mul k.imag) using 1
    rw [re_mul,im_mul]
    ring
  apply ht.cancel hr.norm
  convert (h.real.mul k.imag).sub (h.imag.mul k.real) using 1
  rw [re_mul,im_mul]
  ring

end Ray

end Heat.Helmholtz.Rational
