module

public import Heat.Helmholtz.StiffDisplacement

@[expose] public section

/-! The drift and energy metric have no top variation at the lower traced orders. -/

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

variable {D : Bundle p} {α : ℝ}


lemma shrink {A : germs (p x)} {i j : ℕ} (h : Graded s u x v m n f A)
    (hi : i ≤ m) (hj : j ≤ n) (he : i ≤ j) : Graded s u x v i j f A := by
  induction hi with
  | step _ ih => exact ih h.short
  | refl =>
    induction hj with
    | refl => exact h
    | step hl ih => exact ih (h.down (he.trans hl))

lemma blank (h : Visible s D k) : Graded s u x v 2 4 D.r 0 := by
  have hb : Graded s u x v 2 3 D.b 0 :=
    Ray.lift_eigen h.other D.wave h.nu _
  have ht : Graded s u x v 2 4 (const p D.mu) 0 := const_grade h.mu
  have hr : Graded s u x v 1 4 D.r 0 := by
    refine ⟨Ray.silent h.label,?_⟩
    rw [Ray.trace_zero]
    exact Ray.silent h.drift
  refine ⟨Ray.silent h.label,?_⟩
  rw [Ray.trace_zero,D.drift]
  simpa only [zero_add] using
    (silent_product (ht.short.down (by decide)) (hr.down (by decide)) (by decide)).add
      (silent_product (const_grade h.eta) hb.short (by decide))

lemma metric (h : Visible s D k) : Graded s u x v 2 3 D.W 0 := by
  have dh (i : Fin 3) : Graded s u x v 2 3 (d i D.r) 0 := by
    simpa only [Line.grad,Line.diff_zero] using (blank (u:=u) (x:=x) (v:=v) h).grad (by decide) i
  simpa only [Bundle.W,gram,dotProduct,vector,Finset.sum_const_zero] using
    Graded.sum (fun i => silent_product (dh i) (dh i) (by decide))

lemma drift_blank (h : Visible s D k) : Graded s u x v 1 3 (lap D.r) 0 := by
  simpa only [Ray.trace_zero] using (blank (u:=u) (x:=x) (v:=v) h).next

end Stiff

end Heat.Helmholtz.Rational
