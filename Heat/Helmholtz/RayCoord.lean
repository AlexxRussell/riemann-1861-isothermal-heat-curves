module

public import Heat.Helmholtz.RayImplicit

@[expose] public section

/-! The fixed conic coordinates and their coefficients are rational over the real integers. -/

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

open Polynomial
open Heat.Helmholtz.Invertible (column bend qcoord)
variable {P Q : ∀ y, Bin (p y)}


def literal (p : Ω → Point) (z : ℂ) : ComplexBatch p := fun y => solid (p y) z

lemma Firm.half : Firm s u x v n (literal p (1/2)) := by
  have ht : Firm s u x v n (1+1) := Firm.one.add Firm.one
  apply ht.cancel
  · intro y
    simp
  rw [show (1+1 : ComplexBatch p)*literal p (1/2) = 1 by
    funext y
    change (1+1)*solid (p y) (1/2) = 1
    rw [←map_one (solid (p y)),←map_add,←map_mul]
    norm_num]
  exact .one

lemma Firm.i_half : Firm s u x v n (literal p (Complex.I/2)) := by
  convert (Firm.unitI (p:=p) (s:=s) (u:=u) (x:=x) (v:=v) (n:=n)).mul Firm.half using 1
  funext y
  simp only [ii,literal,Pi.mul_apply,←map_mul]
  ring_nf

def coordinate (p : Ω → Point) (i : Fin 3) : Family p := fun y => qcoord (p y) i

lemma Stable.coord (i : Fin 3) : Stable s u x v n (coordinate p i) := by
  have ht := (Stable.X (s:=s) (u:=u) (x:=x) (v:=v) (n:=n)).mul Stable.X
  fin_cases i
  · convert (Stable.scalar Firm.half).mul (Stable.one.sub ht) using 1
    funext y
    simp [coordinate,qcoord,Conic.coord,embedC,literal,freeX,pow_two]
  · convert (Stable.scalar Firm.i_half).mul (Stable.one.add ht) using 1
    funext y
    simp [coordinate,qcoord,Conic.coord,embedC,literal,freeX,pow_two]
  convert Stable.X (s:=s) (u:=u) (x:=x) (v:=v) (n:=n) using 1
  funext y
  simp [coordinate,qcoord,Conic.coord,freeX]

lemma Stable.sum {K : Type*} [Fintype K] {P : K → Family p}
    (h : ∀ i, Stable s u x v n (P i)) : Stable s u x v n (∑ i, P i) := by
  classical
  generalize (Finset.univ : Finset K) = T
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact .zero
  | @insert i T hi ih => rw [Finset.sum_insert hi];exact (h i).add ih

end Ray

end Heat.Helmholtz.Rational
