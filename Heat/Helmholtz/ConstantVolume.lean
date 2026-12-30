module

public import Heat.Helmholtz.ConstantBall

@[expose] public section

/-! Represent the three successive vertical derivatives and their determinant on a family of analytic pairs. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Null (germs)
open Line (evaluate)
open Realize (Send Transfer)
variable {Ω I : Type} {p : Ω → Point} {o : Point}
  {s : I → Batch p} {φ : Transfer s o}
  {f g : Batch p} {u v : germs o} {a b : Scalar} {μ ν σ c : ℝ}

def metric (f g : Batch p) : Fin 3 → Batch p :=
  ![gram f f,gram f g,gram g g]

def chord (f g : Batch p) := vector f ⨯₃ vector g

def vertical (f g : Batch p) (H : Fin 3 → Batch p) :=
  fun i => walk (chord f g) (H i)

def A (f g : Batch p) := vertical f g (metric f g)
def B (f g : Batch p) := vertical f g (A f g)
def C (f g : Batch p) := vertical f g (B f g)
def normal (f g : Batch p) := A f g ⨯₃ B f g
def torsion (f g : Batch p) := normal f g ⬝ᵥ C f g

lemma metric_at (f g : Batch p) (x : Ω) (i : Fin 3) :
    metric f g i x = Singular.gramVec (f x) (g x) i := by
  fin_cases i
  · exact gram_value f f x
  · exact gram_value f g x
  exact gram_value g g x

lemma vertical_at (f g : Batch p) (x : Ω)
    {H : Fin 3 → Batch p} {X : Fin 3 → germs (p x)}
    (h : ∀ i, H i x = X i) (i : Fin 3) :
    vertical f g H i x = Umbilic.transport (Singular.direction (f x) (g x)) X i := by
  simp only [vertical,walk,chord,Umbilic.transport,Umbilic.walk,Singular.direction,dotProduct,
    Fin.sum_univ_three,cross_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,
    Matrix.cons_val,vector,d,h]

lemma torsion_at (f g : Batch p) (x : Ω) : torsion f g x = volume (f x) (g x) := by
  have hA (i) : A f g i x = Singular.alongGram (f x) (g x) i :=
    vertical_at f g x (metric_at f g x) i
  have hB (i) : B f g i x = Singular.secondGram (f x) (g x) i :=
    vertical_at f g x hA i
  have hC (i) : C f g i x =
      Umbilic.transport (Singular.direction (f x) (g x)) (Singular.secondGram (f x) (g x)) i :=
    vertical_at f g x hB i
  simp only [torsion,volume,normal,Ray.minor,dotProduct,Fin.sum_univ_three,cross_apply,
    Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Matrix.cons_val,hA,hB,hC]

end ConstantMode

end Heat.Helmholtz.Rational
