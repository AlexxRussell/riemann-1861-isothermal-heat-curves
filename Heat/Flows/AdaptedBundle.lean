module

public import Heat.Flows.AdaptedHeight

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

/-- A tilted coordinate patch with chosen square roots of the two
basic diagonal entries in the plane metric. -/
structure Bundle (U : Space K) (E : Triad K) (S : Frame K)
    (a u A B Q C y H J : K) : Prop where
  coord : Coordinates U E S
  conn : Connection E S
  tilt : Tilt S a u A B Q C y
  normal : H^2 = S.O
  width : J^2 = B

def adapted (U : Space K) (E : Triad K) (S : Frame K)
    (a u A B Q C y H J : K) : Leaf K where
  U := U
  E := tiltFrame E H J y
  y := y
  a := -S.h/J
  b := (S.A/2+a+u*B)/H
  g := S.h/J
  j := u*A/H
  k := (S.Q-y₀ S)/J
  o := u*A/H
  p := (S.A/2-a-u*B)/H
  q := height S a u B Q C/J

namespace Bundle
variable {U : Space K} {E : Triad K} {S : Frame K}
  {a u A B Q C y H J : K} (h : Bundle U E S a u A B Q C y H J)
include h

lemma nz : J ≠ 0 := by
  intro he
  exact h.tilt.width (by rw [← h.width,he]; simp)

lemma scaled : Scaled E S.O S.z H J y :=
  ⟨h.conn.m,h.normal,h.width.trans h.tilt.relation,h.nz⟩

lemma radial :
    U.walk (tiltFrame E H J y).r = H⁻¹ • S.R := by
  simp only [tiltFrame,walk_smul,h.coord.R]

lemma lateral :
    U.walk (tiltFrame E H J y).d = J⁻¹ • (S.D+y • S.T) := by
  simp only [tiltFrame,walk_smul,walk_add,h.coord.D,h.coord.T]

lemma last :
    U.walk (tiltFrame E H J y).t = J⁻¹ • (S.T+(-y) • S.D) := by
  simp only [tiltFrame,walk_smul,walk_add,h.coord.D,h.coord.T]

end Bundle

end Shear
end Moving
end Heat.Flows
