module

public import Heat.Flows.MovingSide

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {P : Space K} {E : Triad K} {S : Frame K}

namespace Coordinates
variable (h : Coordinates P E S)
include h

variable (s : Scales P E S)
include s
variable [CharZero K]

theorem brackets : Brackets S := by
  have c := h.connection s
  constructor
  · have he : act (P.walk E.r) E.d - act (P.walk E.d) E.r = (-2*S.β) • E.t := by
      rw [h.R,h.D,c.rd,c.dr]
      unfold Triad.lin
      module
    intro f
    simpa only [h.R,h.D,h.T] using P.bracket_mul he f
  · have he : act (P.walk E.r) E.t - act (P.walk E.t) E.r = (S.α-S.γ) • E.t := by
      rw [h.R,h.T,c.rt,c.tr]
      unfold Triad.lin
      module
    intro f
    simpa only [h.R,h.T] using P.bracket_mul he f
  · have he : act (P.walk E.d) E.t - act (P.walk E.t) E.d = (-S.F) • E.t := by
      rw [h.D,h.T,c.dt,c.td]
      unfold Triad.lin
      module
    intro f
    simpa only [h.D,h.T] using P.bracket_mul he f

theorem no_drift (hz : S.T S.z ≠ 0) (hA : S.T S.A = 0) (hb : S.T S.b = 0)
    (hP : S.T S.P = 0) (hQ : S.T S.Q = 0) (hf : S.T S.f = 0) (hh : S.T S.h = 0) :
    S.b = 0 := by
  have b := h.brackets s
  have a : Basic S :=
    ⟨h.m.nz,hz,b.preserveR,b.preserveD,s.to',hA,hb,hP,hQ,hf,hh,h.rz s,s.dz,s.tz⟩
  exact a.no_drift ((h.connection s).flat b a)

end Coordinates

end Moving
end Heat.Flows
