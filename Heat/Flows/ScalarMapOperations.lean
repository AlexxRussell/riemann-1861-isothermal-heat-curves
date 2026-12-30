module

public import Heat.Flows.ScalarMapVector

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


variable {L : Type*} [Field L] {U : Space K} {W : Space L}

def extendPatch (P : Patch K) (M : Extension P.P W) : Patch L :=
  ⟨W,M.i P.r,M.i P.s,M.i P.H,M.i P.p,M.i P.d,M.i P.q,M.i P.c⟩

namespace Extension
variable {P : Patch K} (M : Extension P.P W)

lemma regular (h : P.Regular) : (extendPatch P M).Regular := by
  constructor
  · change M.i P.H ^ 2*W.speed (M.i P.r) = 1
    rw [M.speed,← map_pow,← map_mul,show P.H^2*P.P.speed P.r = 1 from h.norm,map_one]
  · change W.grad (M.i P.r) ⬝ᵥ W.grad (M.i P.s) = 0
    rw [M.grad,M.grad,M.dot,h.orth,map_zero]
  · change W.speed (M.i P.s) ≠ 0
    rw [M.speed]
    exact M.nz h.nz
  · change W.lap (M.i P.r) = M.i P.p+M.i P.d*W.speed (M.i P.s)
    rw [M.lap,h.lapr,M.speed,map_add,map_mul]
    rfl
  · change W.lap (M.i P.s) = M.i P.q+M.i P.c*W.speed (M.i P.s)
    rw [M.lap,h.laps,M.speed,map_add,map_mul]
    rfl
  · change W.fibre (M.i P.r) (M.i P.s) (W.speed (M.i P.s)) ≠ 0
    rw [M.speed,M.fibre]
    exact M.nz h.varying
  · change W.fibre (M.i P.r) (M.i P.s) ((M.i P.H)^2) = 0
    rw [← map_pow,M.fibre,show P.P.fibre P.r P.s (P.H^2) = 0 from h.basicO,map_zero]
  · change W.fibre (M.i P.r) (M.i P.s) (M.i P.p) = 0
    rw [M.fibre,h.basicp,map_zero]
  · change W.fibre (M.i P.r) (M.i P.s) (M.i P.d) = 0
    rw [M.fibre,h.basicd,map_zero]
  · change W.fibre (M.i P.r) (M.i P.s) (M.i P.q) = 0
    rw [M.fibre,h.basicL,map_zero]
  · change W.fibre (M.i P.r) (M.i P.s) (M.i P.c) = 0
    rw [M.fibre,h.basicc,map_zero]

end Extension

end Shear
end Moving
end Heat.Flows
