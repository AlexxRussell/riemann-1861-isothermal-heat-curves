module

public import Heat.Flows.ReducedFirst

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

variable {D L : Coeff p} {R : Residual p} {J : Ideal (germs p)}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]


/-- The leading pair is tested against the transverse quadratic. This
works also in an indefinite chart when the symbols are coprime. -/
inductive Active (D : Coeff p) (R : Residual p) : ℕ → Prop where
  | three : evaluate p (D.resultant R.r R.s) ≠ 0 → Active D R 3
  | two : R.r = 0 → R.s = 0 → evaluate p (D.resultant R.m R.n) ≠ 0 → Active D R 2
  | one : R.r = 0 → R.s = 0 → R.m = 0 → R.n = 0 →
      evaluate p (D.resultant R.u R.v) ≠ 0 → Active D R 1

theorem Active.order {r : ℕ} (h : Active D R r) : 1 ≤ r ∧ r ≤ 3 := by
  cases h <;> norm_num

theorem Active.bound {r : ℕ} (h : Active D R r) (e : TwoSheet.Model V p)
    (hd : ∀ v, D.transverse (e.expr v) = 0) (hR : ∀ v, R.act (e.expr v) = 0) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ 2*r := by
  cases h with
  | three h => exact Reduced.bound e h hd hR
  | two ha hb h => exact rank_four e ha hb h hd hR
  | one ha hb hc hd' h =>
    refine rank_two e h hd ?_
    intro v
    simpa only [Residual.act,ha,hb,hc,hd',zero_mul,zero_add] using hR v

theorem finite_type {r : ℕ} (h : Active D (D.Rop L) r) (e : TwoSheet.Model V p)
    (A : Module.End ℝ V) (hd : ∀ v, D.transverse (e.expr v) = 0)
    (hl : ∀ v, e.expr (A v) = L.op (e.expr v)) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ 2*r :=
  h.bound e hd fun v => Coeff.constraint (hd v) (by rw [← hl];exact hd _)

end Reduced
end Heat.Flows
