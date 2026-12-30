module

public import Heat.Helmholtz.RayAdd

@[expose] public section

/-! The nonlinear product rule for reduced Laplacians transports the exact infinitesimal variation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

lemma linear_lap {o : Point} (a b c d : germs o) :
    Line.lap (a*d + c*b) = (Line.lap a*d + Line.lap c*b) +
      (a*Line.lap d + c*Line.lap b) +
      2*(∑ i, (Line.grad a i*Line.grad d i + Line.grad c i*Line.grad b i)) := by
  rw [Line.lap_add,Recovery.lap_mul,Recovery.lap_mul,Finset.sum_add_distrib]
  unfold dotProduct
  ring

lemma Graded.mul (h : Graded s u x v m (n+1) f F) (k : Graded s u x v m (n+1) g G)
    (hm : m ≤ n) : Graded s u x v m (n+1) (f*g) (F*g x + f x*G) := by
  induction m generalizing n f g F G with
  | zero => exact h.now.mul k.now
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hl : m ≤ n := by omega
      have a := ih h.next (k.short.down (by omega)) hl
      have b := ih (h.short.down (by omega)) k.next hl
      have c := Graded.sum (fun i => ih (h.short.grad (by omega) i)
        (k.short.grad (by omega) i) hl)
      refine ⟨h.now.mul k.now,?_⟩
      rw [lap_mul,linear_lap,two_mul,two_mul]
      exact (a.add b).add (c.add c)

lemma Graded.prod (h : Graded s u x v m n f F) (k : Graded s u x v m n g G)
    (hm : m < n) : Graded s u x v m n (f*g) (F*g x + f x*G) := by
  cases n with
  | zero => omega
  | succ n => exact h.mul k (by omega)

end Ray

end Heat.Helmholtz.Rational
