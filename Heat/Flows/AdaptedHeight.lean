module

public import Heat.Flows.AdaptedSide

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

variable [CharZero K]
variable {S : Frame K} {a u A B Q C y : K}

namespace Tilt
variable (p : Tilt S a u A B Q C y)
include p

omit [CharZero K] in
lemma constant : S.T (height S a u B Q C) = 0 := by
  obtain ⟨h₀,h₁,_⟩ := p.frame.y_basic
  simp [height,Derivation.leibniz,h₀,h₁,p.frame.basic.tQ,p.frame.slope,p.roots.right,
    p.roots.zero,p.roots.basic]

lemma basic_root {G : K} (hg : G^2 = B) : S.T G = 0 := by
  have hn : G ≠ 0 := by intro hh; exact p.width (by rw [← hg,hh]; simp)
  have he := congrArg S.T hg
  rw [d_sq,p.roots.right] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero two_ne_zero hn)

end Tilt

end Shear
end Moving
end Heat.Flows
