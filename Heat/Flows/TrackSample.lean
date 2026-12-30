module

public import Heat.Flows.TrackCompletion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection


namespace Jet
variable {u w : Track p} {r s : GermRow p} {z : Four (Track p)} {T S : GermTable p}

def sample (p : Labels) : Track p →+ Stream ℝ where
  toFun w j := evaluate p (w j)
  map_zero' := funext fun _ => map_zero (evaluate p)
  map_add' x y := funext fun j => map_add (evaluate p) (x j) (y j)

lemma at_sample {F : Family} {a : Poly p} (h : Presented p F a) (u : Track p) :
    sample p (operate a u) = operate (F p) (sample p u) := by
  induction h generalizing u with
  | lift h =>
    rw [op_C,op_C]
    funext j
    exact (map_mul (evaluate p) _ (u j)).trans (congrArg (· * evaluate p (u j)) (evaluate_at h))
  | var => rw [op_X,op_X]; rfl
  | add h k ih ik => rw [op_add,Pi.add_apply,op_add,map_add,ih,ik]
  | mul h k ih ik => rw [op_mul,Pi.mul_apply,op_mul,ih,ik]
  | congr h e ih => rw [ih,e.self_of_nhds]

lemma sample_contract {R : PolyRow} (h : Entries p R r) (z : Four (Track p)) :
    sample p (contract r z) = contract (point R p) (fun i => sample p (z i)) := by
  rw [contract,map_sum,contract]
  exact Finset.sum_congr rfl fun i _ => at_sample (h i) _

def kernel (z : Four (Stream ℝ)) : Space where
  carrier := {r | contract r z = 0}
  zero_mem' := by simp [contract]
  add_mem' := by
    intro r s hr hs
    change contract (r + s) z = 0
    rw [add,show contract r z = 0 from hr,show contract s z = 0 from hs,add_zero]
  smul_mem' := by
    intro a r hr
    change contract (a • r) z = 0
    rw [scale,show contract r z = 0 from hr,map_zero]

theorem kills {A B : PolyMatrix} (ha : Coeffs p A T) (hb : Coeffs p B S)
    (h : Fills e₁ T z) (k : Fills e₂ S z) :
    spanAt (rowField A B) p ≤ kernel (fun i => sample p (z i)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  change contract (point (extend A B w) p) _ = 0
  rw [← sample_contract (extend_entries ha hb _),h.kills k,map_zero]

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
