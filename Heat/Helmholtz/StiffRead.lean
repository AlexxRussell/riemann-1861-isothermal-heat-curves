module

public import Heat.Helmholtz.StiffSource

@[expose] public section

/-! Restriction of the rational table to the eigenvalues and the three eigenmodes. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}

open Realize (Send Transfer)
variable {φ : Transfer s o} {T : Slot → germs o} {y : Slot → ℝ}


def modes {R : Type*} [CommRing R] (T : Slot → R) : Fin 3 → R :=
  ![T root - T (shear false) * T other,T other,T (height 0) + T (shear true) * T other]

def sectionOf {R : Type*} [CommRing R] (T : Slot → R) : Ray.Coordinate 0 → R :=
  Sum.elim (fun i => T (freq i)) (fun a => modes T a.1)

def spec (y : Slot → ℝ) : Cylinder.Spec :=
  ⟨y (freq 0),y (freq 1),y (freq 2),y (shear false),y (shear true)⟩

def Represents (φ : Transfer s o) (D : Bundle p) (z : ComplexBatch p)
    (T : Slot → germs o) := ∀ j, Send φ (state D z j) (T j)

lemma Represents.mode (h : Represents φ D z T) (i : Fin 3) :
    Send φ (D.modes i) (modes T i) := by
  fin_cases i
  · exact (h root).sub ((h (shear false)).mul (h other))
  · exact h other
  exact (h (height 0)).add ((h (shear true)).mul (h other))

lemma Represents.modes (h : Represents φ D z T) :
    Ray.Represents φ D.source 0 (sectionOf T) := by
  rintro (i|⟨i,j,k⟩)
  · exact h (freq i)
  fin_cases j
  fin_cases k
  exact h.mode i

lemma entries (hm : ∀ i, evaluate o (T i) = y i) :
    ∀ j, evaluate o (sectionOf T j) = sectionOf y j := by
  rintro (i|⟨i,j,k⟩)
  · exact hm (freq i)
  change evaluate o (modes T i) = modes y i
  fin_cases i <;> simp [modes,map_sub,map_add,map_mul,hm]

end Stiff

end Heat.Helmholtz.Rational
