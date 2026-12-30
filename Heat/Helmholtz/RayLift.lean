module

public import Heat.Helmholtz.RayChain
public import Heat.Helmholtz.RayBend

@[expose] public section

/-! Real and imaginary components of the linearized vertical derivative. -/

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

variable {A : Fin 3 → Batch p} {R W : GA (p x)}


structure Lifted (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (A : Fin 3 → Batch p) (n : ℕ) (Y : ComplexBatch p) (R : GA (p x)) : Prop where
  real : Vertical s u x v A n (re Y) R.re
  imag : Vertical s u x v A n (im Y) R.im

lemma Lifted.of_real (h : Vertical s u x v A n f F) :
    Lifted s u x v A n (raiseReal f) (lift (p x) F) := by
  refine ⟨h,?_⟩
  change Vertical s u x v A n 0 0
  refine ⟨.of_jet Jet.zero,?_⟩
  simp only [walk,vector,dotProduct,d_zero,mul_zero,Finset.sum_const_zero]
  exact .zero

lemma Lifted.add (h : Lifted s u x v A n Y R) (k : Lifted s u x v A n Z W) :
    Lifted s u x v A n (Y+Z) (R+W) := ⟨h.real.add k.real,h.imag.add k.imag⟩

lemma Lifted.sub (h : Lifted s u x v A n Y R) (k : Lifted s u x v A n Z W) :
    Lifted s u x v A n (Y-Z) (R-W) := ⟨h.real.sub k.real,h.imag.sub k.imag⟩

lemma Lifted.mul (h : Lifted s u x v A (n+1) Y R) (k : Lifted s u x v A (n+1) Z W) :
    Lifted s u x v A (n+1) (Y*Z) (R*Z x + Y x*W) := by
  constructor
  · rw [re_mul]
    convert (h.real.mul k.real).sub (h.imag.mul k.imag) using 1
    simp only [QuadraticAlgebra.re_add,Elliptic.real_mul,re,im]
    ring
  rw [im_mul]
  convert (h.real.mul k.imag).add (h.imag.mul k.real) using 1
  simp only [QuadraticAlgebra.im_add,Elliptic.imag_mul,re,im]
  ring

lemma Lifted.up (ha : ∀ i, Jet s (n+1) (A i)) (h : Firm s u x v (n+2) Y) :
    Lifted s u x v A (n+1) Y 0 := ⟨.up ha h.real.same,.up ha h.imag.same⟩

lemma Lifted.silent (h : Lifted s u x v A n Y R) (hv : Probe (readAt p) s u x v)
    (hz : Y = 0) : R ∈ ScalarJet.cvanish (p x) n := by
  subst Y
  exact ScalarJet.c_parts.mpr ⟨h.real.silent hv rfl,h.imag.silent hv rfl⟩

lemma Lifted.sum {K : Type*} [Fintype K] {Y : K → ComplexBatch p} {R : K → GA (p x)}
    (h : ∀ i, Lifted s u x v A n (Y i) (R i)) :
    Lifted s u x v A n (∑ i, Y i) (∑ i,R i) := by
  classical
  generalize (Finset.univ : Finset K) = T
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have hz : Vertical s u x v A n 0 0 := by
      refine ⟨.of_jet Jet.zero,?_⟩
      simp only [walk,vector,dotProduct,d_zero,mul_zero,Finset.sum_const_zero]
      exact .zero
    exact ⟨hz,hz⟩
  | @insert i T hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h i).add ih

end Ray

end Heat.Helmholtz.Rational
