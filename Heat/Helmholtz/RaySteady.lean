module

public import Heat.Helmholtz.RayCancel

@[expose] public section

/-! Elementary rules for a vanishing leading variation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}


lemma Steady.of_jet (h : Jet s n f) : Steady s u x v n f := silent h

lemma Steady.jet (h : Steady s u x v (n+1) f) : Jet s n f := Sense.jet h

lemma Steady.grad (h : Steady s u x v (n+1) f) (i : Fin 3) : Steady s u x v n (d i f) :=
  by simpa only [Steady,Line.grad,Line.diff_zero] using Sense.grad h i

lemma Steady.up (h : Known (readAt p) s f) (k : ∀ i, Steady s u x v n (d i f)) :
    Steady s u x v (n+1) f := ⟨h,map_zero _,fun i => by
      rw [Line.grad,Line.diff_zero]
      exact k i⟩

lemma Steady.down (h : Steady s u x v (n+1) f) : Steady s u x v n f := Sense.down h

lemma Steady.le (h : Steady s u x v n f) (hk : m ≤ n) : Steady s u x v m f := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.down

lemma Steady.add (h : Steady s u x v n f) (k : Steady s u x v n g) :
    Steady s u x v n (f+g) := by simpa only [Steady,add_zero] using Sense.add h k

lemma Steady.sub (h : Steady s u x v n f) (k : Steady s u x v n g) :
    Steady s u x v n (f-g) := by simpa only [Steady,sub_zero] using Sense.sub h k

lemma Steady.mul (h : Steady s u x v (n+1) f) (k : Steady s u x v (n+1) g) :
    Steady s u x v (n+1) (f*g) := by
  simpa only [Steady,mul_zero,zero_mul,add_zero] using Sense.mul h k

lemma Steady.cancel (h : Steady s u x v (n+1) f) (hr : Good (readAt p) f)
    (k : Steady s u x v (n+1) (f*g)) : Steady s u x v (n+1) g := by
  apply Sense.cancel h hr
  rw [zero_mul]
  exact k

end Ray

end Heat.Helmholtz.Rational
