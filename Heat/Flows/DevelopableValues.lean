module

public import Heat.Flows.DevelopableRegularity

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable [CharZero K]

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

variable (J : Pair F N w x y)
include J

lemma width : F.s ≠ 0 := by
  intro hs
  have hi := H.ps J
  rw [hs,map_zero] at hi
  have hl : F.l = -F.a := by linear_combination -hi
  have ha : F.a ≠ 0 := by simpa [hl] using H.nz
  have he := H.va
  rw [F.v,hs,hl,H.la] at he
  have hq : F.q = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination -he
  have hp := H.pq
  rw [hq,map_zero,add_zero] at hp
  have hp₀ : F.p = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_right ha)
  have ht : F.t₁ = 0 := by
    rw [Plane.t₁,hl,F.v,hs,zero_mul,zero_add,map_neg,H.la]
    field_simp
    ring
  have hw := H.lw_rate J
  rw [hq,neg_zero,zero_mul] at hw
  apply H.varying
  rw [z,H.nw,Plane.t₀,ht,hp₀,hq,F.v,hs,hw,map_zero]
  ring

lemma laws : Laws F :=
  ⟨H.nz,H.width J,H.bracket,H.ps J,H.ls J,H.la,H.ll_rate J,H.lp_law,H.lq,H.pq,H.va,H.pt J⟩

end Axes

end Developable
end Moving
end Heat.Flows
