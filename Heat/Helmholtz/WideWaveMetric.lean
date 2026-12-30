module

public import Heat.Helmholtz.WideWaveGraded

@[expose] public section

/-! When both modes vary in their sixth jets, the fifth-order response of the metric is the symmetrized gradient pairing. -/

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
open Ray (Graded)
open ConstantMode (chord normal metric vertical torsion)
variable {Ω I J : Type} [Fintype J] {q : Ω → Point} {s : I → Batch q} {t : J → Batch q}
  {x : Ω} {z : J → ℝ} {f g : Batch q} {F G : germs (q x)}
  {A B : Fin 3 → Batch q}

lemma gram_watch (h : Watch s t x z 6 f F) (k : Watch s t x z 6 g G) :
    Watch s t x z 5 (gram f g) (change (Line.grad (f x)) (Line.grad (g x)) F G) := by
  have hh (i : Fin 3) := (h.grad (by decide) i).mul (k.grad (by decide) i) (by decide)
  have he := Graded.sum hh
  unfold change Umbilic.walk
  rw [dotProduct_comm (Line.grad (g x))]
  simp only [Finset.sum_add_distrib] at he
  exact he

lemma metric_watch (h : Watch s t x z 6 f F) (k : Watch s t x z 6 g G) (i : Fin 3) :
    Watch s t x z 5 (metric f g i) (drift (Line.grad (f x)) (Line.grad (g x)) F G i) := by
  fin_cases i
  · exact gram_watch h h
  · exact gram_watch h k
  exact gram_watch k k

lemma chord_watch (h : Watch s t x z 6 f F) (k : Watch s t x z 6 g G) (i : Fin 3) :
    Watch s t x z 4 (ConstantMode.chord f g i) 0 :=
  fixed_cross (A:=vector f) (B:=vector g) (fun j => drop (h.grad (by decide) j))
    (fun j => drop (k.grad (by decide) j)) i

lemma at_chord (f g : Batch q) (x : Ω) (i : Fin 3) :
    ConstantMode.chord f g i x = Singular.direction (f x) (g x) i := by
  fin_cases i <;> rfl

lemma watch_walk (h : ∀ i, Watch s t x z (n+2) (ConstantMode.chord f g i) 0)
    {a : Batch q} (k : Watch s t x z (n+3) a F) :
    Watch s t x z (n+2) (walk (ConstantMode.chord f g) a)
      (Umbilic.walk (Singular.direction (f x) (g x)) F) := by
  have he := Graded.sum fun i => fixed_mul (h i) (k.grad (by omega) i)
  simp only [at_chord] at he
  exact he

end WideWave

end Heat.Helmholtz.Rational
