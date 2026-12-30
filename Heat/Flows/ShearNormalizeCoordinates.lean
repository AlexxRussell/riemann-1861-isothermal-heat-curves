module

public import Heat.Flows.ShearCanonicalExclude
public import Heat.Flows.MinimalLevelExclusion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Exceptional
namespace Table
variable (P : Table K) (x : K)

def s := -(P.m*x)/P.l
def w := x^3/P.l

end Table

namespace Leading
variable {S : Frame K} {x : K} {P : Table K} [CharZero K] (h : Leading S x P)
include h

lemma rl : S.R P.l = P.o*P.l := by
  have hi := h.steady
  unfold W at hi
  push_cast at hi
  rw [r,h.cl.fixed]
  linear_combination hi

lemma rm : S.R P.m = 0 := by
  rw [r,h.cm.fixed,h.m]
  ring

omit [CharZero K] in
lemma nx : P.l*x ≠ 0 := mul_ne_zero h.hl h.toSystem.toHyp.nz

omit [CharZero K] in
lemma nw : P.w x ≠ 0 := div_ne_zero (pow_ne_zero _ h.toSystem.toHyp.nz) h.hl

lemma rq : (q S-P.o)*P.w x = 1-P.s x := by
  have hi := h.velocity_form.1
  rw [u] at hi
  rw [Table.w,Table.s]
  apply mul_left_cancel₀ h.nx
  have hn := h.hl
  linear_combination (norm := (field_simp; ring)) hi

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
