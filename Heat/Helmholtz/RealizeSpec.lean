module

public import Heat.Helmholtz.RealizeWord

@[expose] public section

/-! The realized germ is uniquely determined by all evaluated words. Coordinate derivatives suffice for separation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

open Null (germs atPoint)
open Line (evaluate grad)
variable {o : Point} {F : Scalar} {f g : germs o}

def Spec (E : Space A) (a : A) (f : germs o) :=
  ∀ w, evaluate o ((ringAt o).word w f) = E.χ (E.word w a)

lemma Spec.value (h : Spec E a f) : evaluate o f = E.χ a := h []

lemma Spec.diff (h : Spec E a f) (i : Fin 3) : Spec E (E.D i a) (Line.grad f i) :=
  fun w => h (i::w)

lemma Spec.jets (h : Spec E a f) (k : Spec E a g) (n : ℕ) :
    f-g ∈ Recovery.jet (Line.vanish o 0) n := by
  induction n generalizing a f g with
  | zero => rw [Recovery.at_zero,Line.zero_jet,map_sub,h.value,k.value,sub_self]
  | succ n ih =>
    apply Recovery.raise (ih h k)
    intro i
    rw [Line.grad_sub,Pi.sub_apply]
    exact ih (h.diff i) (k.diff i)

lemma Spec.unique (h : Spec E a f) (k : Spec E a g) : f = g := by
  apply sub_eq_zero.mp
  apply Line.separated
  intro n
  rw [←Recovery.jet_point]
  exact h.jets k n

lemma Spec.add (h : Spec E a f) (k : Spec E b g) : Spec E (a+b) (f+g) := by
  intro w
  rw [Space.word_add,Space.word_add,map_add,map_add,h w,k w]

lemma Spec.int (E : Space A) (o : Point) (j : ℤ) : Spec E (j:A) (j:germs o) := by
  intro w
  cases w with
  | nil => rw [Space.word,Space.word,map_intCast,map_intCast]
  | cons i w => rw [Space.word,Space.word,Space.constant,Space.constant,
      Space.word_zero,Space.word_zero,map_zero,map_zero]

lemma Spec.mul (h : Spec E a f) (k : Spec E b g) : Spec E (a*b) (f*g) := by
  intro w
  induction w generalizing a b f g with
  | nil => rw [Space.word,Space.word,map_mul,map_mul,h.value,k.value]
  | cons i w ih =>
    rw [Space.word,Space.word,Space.mul,Space.mul,Space.word_add,Space.word_add,map_add,map_add]
    exact congrArg₂ (· + ·) (ih (h.diff i) k) (ih h (k.diff i))

end Realize

end Heat.Helmholtz.Rational
