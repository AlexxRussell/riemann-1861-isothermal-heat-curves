module

public import Heat.Flows.ScalarMapLabels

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


variable [CharZero K] {P : Patch K} {a u A B Q C x z : K}

/-- The repeated-root branch forces an actual ambient translation
preserving the foliation. The proof includes the triple-root case. -/
theorem Affine.symmetry (h : Affine P.frame a u) (hd : Repeated P.frame u A B Q C)
    (hr : P.Regular) (hi : Anisotropic K) (hx : Jets P.P P.frame x z) :
    Symmetry P := by
  obtain ⟨y,p⟩ := h.tilt hd hi.one
  obtain ⟨ha,hv⟩ := p.descend hr hi hx
  obtain ⟨c,hc,ht,hh⟩ := hv.scale (axis_ne (S := P.frame) hr.metric _ _)
  have hn : offset P.frame u A B ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hd.slope ha) p.width) h.nonnormal
  obtain ⟨h₁,h₂⟩ := fixed_axis (y := y) hr hc hn
  exact ⟨_,hh,h₁,h₂,fun _ he => p.stable ht he⟩

end Shear
end Moving
end Heat.Flows
