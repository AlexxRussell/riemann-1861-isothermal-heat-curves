module

public import Heat.Helmholtz.RayTraceLine

@[expose] public section

/-! An analytic one-dimensional germ is determined by its axial Taylor coefficients. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Heat.Helmholtz.Rational.Cauchy (First Law Along Admissible axial)
open Realize (Invariant gen Transfer Send)
variable {l : Fin 3} {K : Type} {a : K → Batch p} {c : Bool → Batch p}

open Null (atPoint)
open ODEBasis (Derivative derivatives)
variable {o : Point}


lemma Univariate.next {f : germs 0} (h : Univariate l f) :
    Univariate l (Line.grad f l) := by
  intro i hi
  change Null.diff (axis i) (Null.diff (axis l) f) = 0
  rw [Null.comm,show Null.diff (axis i) f = 0 from h i hi,Line.diff_zero]

lemma Univariate.equal {f g : germs 0} (h : Univariate l f) (k : Univariate l g)
    (he : ∀ n : ℕ, evaluate 0 ((ordinary 0 l).act^[n] f) =
      evaluate 0 ((ordinary 0 l).act^[n] g)) : f = g := by
  have hs : Realize.Spec (Realize.ringAt 0) g f := by
    intro w
    induction w generalizing f g with
    | nil => exact he 0
    | cons i w ih =>
      change evaluate 0 ((Realize.ringAt 0).word w (Line.grad f i)) =
        evaluate 0 ((Realize.ringAt 0).word w (Line.grad g i))
      by_cases hi : i = l
      · subst i
        exact ih h.next k.next fun n => he (n+1)
      rw [h i hi,k i hi]
  exact hs.unique (fun _ => rfl)

def readings (l : Fin 3) (Y : K → germs 0) :=
  evaluate 0 ∘ derivatives (ordinary 0 l) Y

lemma readings_factorial [Fintype K] (l : Fin 3) (Y : K → germs 0) :
    Factorial (readings l Y) := by
  have he : Realize.Horizontal (Realize.ringAt 0) 0 (RingHom.id (germs 0)) :=
    ⟨fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨M,B,hM,hB,hh⟩ := Cauchy.line_condition Y l he
  refine ⟨M,B,hM,hB,fun i n => ?_⟩
  rw [readings,Function.comp_apply,derivatives,shifted]
  exact hh i n

lemma univariate_equal {Y Z : K → germs 0} (hy : ∀ i, Univariate l (Y i))
    (hz : ∀ i, Univariate l (Z i)) (he : readings l Y = readings l Z) : Y = Z :=
  funext fun i => (hy i).equal (hz i) fun n => congrFun he (i,n)

end Ray

end Heat.Helmholtz.Rational
