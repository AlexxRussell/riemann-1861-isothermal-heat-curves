module

public import Heat.Helmholtz.WideWaveMatrix

@[expose] public section

/-! Pair the three third vertical derivatives of the metric variation with the Gram normal. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Null (diff)
open Conic (coord coord_degree)
variable {F G a b : germs p} {V W : Fin 3 → germs p}
variable {X Y Z T : Coef}
variable {A B D : Fin 3 → germs p}

def front (D A B : Fin 3 → germs p) := (D 0 + D 0) • A + D 1 • B
def back (D A B : Fin 3 → germs p) := D 1 • A + (D 2 + D 2) • B

def change (A B : Fin 3 → germs p) (u v : germs p) :=
  Umbilic.walk B u + Umbilic.walk A v

def drift (A B : Fin 3 → germs p) (u v : germs p) : Fin 3 → germs p :=
  ![change A A u u,change A B u v,change B B v v]

def variation (V D A B : Fin 3 → germs p) (u v : germs p) :=
  ∑ i, D i * third V (drift A B u v i)

lemma variation_code (hu : Symbol u v 5 u 1 0) (hv : Symbol u v 5 v 0 1)
    (V D A B : Fin 3 → germs p) :
    Symbol u v 1 (variation V D A B u v) (coded V^3*coded (front D A B))
      (coded V^3*coded (back D A B)) := by
  have h₀ := (((hu.walk A).add (hu.walk A)).third V).mul (D 0)
  have h₁ := (((hu.walk B).add (hv.walk A)).third V).mul (D 1)
  have h₂ := (((hv.walk B).add (hv.walk B)).third V).mul (D 2)
  rw [variation,Fin.sum_univ_three,front,back,coded_add,coded_add,coded_smul,coded_smul,
    coded_smul,coded_smul,mark_add,mark_add]
  convert (h₀.add h₁).add h₂ using 1
  · rfl
  · ring
  ring

lemma solves_of_change (h : Symbol u v 1 F (coded V^3*coded A) (coded V^3*coded B))
    (h₀ : F ∈ vanish p 2) (h₁ : Line.lap F ∈ vanish p 1) :
    Solves (matrix V A B) (Conic.form 6 u) (Conic.form 6 v) := by
  constructor
  · intro P hp
    exact (h.value P hp).symm.trans (Conic.form_zero h₀ _)
  intro P hp
  exact (mul_eq_zero.mp ((h.shift P hp).symm.trans (Conic.form_zero h₁ _))).resolve_left
    (by norm_num)

end WideWave

end Heat.Helmholtz.Rational
