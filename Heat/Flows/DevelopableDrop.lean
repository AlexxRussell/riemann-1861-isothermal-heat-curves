module

public import Heat.Flows.DevelopableLog

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Laws

variable {F : Plane K} (h : Laws F)
include h

variable (ha : F.a ≠ 0)
include ha

variable (he : F.e+F.c = 0)
include he

omit ha in
lemma drop : F.l+F.a = F.b := by
  apply mul_left_cancel₀ h.width
  unfold Plane.e Plane.c Plane.m at he
  linear_combination he

lemma pm : F.P F.m = F.V F.b+F.b*F.l := by
  have hh : F.m = F.b*F.s-F.c := by
    unfold Plane.e at he
    linear_combination he
  have hi := congrArg F.P hh
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ps,h.pc] at hi
  rw [F.v,h.lb]
  have hn := h.bc ha
  unfold Plane.c Plane.d Plane.m at hn
  apply mul_left_cancel₀ h.width
  linear_combination F.s*hi + hn

lemma pmm : F.V F.b = F.p*F.m := by
  have hi := congrArg F.P (h.bc ha)
  rw [map_neg,Plane.d,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.pc,h.pq,h.pm ha he] at hi
  rw [F.v,h.lb,Plane.c] at hi
  rw [F.v,h.lb]
  apply mul_left_cancel₀ (h.sum_ne ha)
  linear_combination hi

lemma cancellation : F.V F.b = 0 ∧ F.p = 0 := by
  have hi := h.transport
  have hu : F.P F.m-F.p*F.m = F.b*F.l := by rw [h.pm ha he,h.pmm ha he]; ring
  rw [hu,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hi
  have hl : F.t₁*F.l = F.l^2 + F.V F.l := by
    rw [Plane.t₁,add_mul,div_mul_cancel₀ _ h.nz,sq]
  have hv : F.V F.b = 0 := by
    apply mul_left_cancel₀ h.nz
    linear_combination hi + F.b*hl
  exact ⟨hv,(mul_eq_zero.mp ((h.pmm ha he).symm.trans hv)).resolve_right h.mn⟩

end Laws

end Developable
end Moving
end Heat.Flows
