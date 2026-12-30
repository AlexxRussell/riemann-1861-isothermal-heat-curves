module

public import Heat.Flows.PrincipalRatio

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Principal

namespace Leaf
variable (A : Leaf K) (t : K)

def P := t • (A.R+A.s • A.D)
def L := t • (A.D+(-A.s) • A.R)
def F : Plane K where
  P := A.P t
  L := A.L t
  a := t*(A.a+A.s*A.b)+t^2*A.P t A.s
  l := A.g*(1+A.s^2)/t
  s := A.s
  p := t*(A.p+A.s*A.q)
  q := t*(A.q-A.s*A.p)
def beta := t*(A.b+(-A.s)*A.a)+t^2*A.L t A.s
def omega := (A.o-t^2*A.D A.s)/t
def w := t*A.y

lemma P_apply (x : K) : (A.F t).P x = t*(A.R x+A.s*A.D x) := rfl
lemma L_apply (x : K) : (A.F t).L x = t*(A.D x+(-A.s)*A.R x) := rfl

lemma first : A.U.walk (turn A.E A.s t).r = (A.F t).P := by
  simp only [turn,walk_add,walk_smul]
  rfl

lemma second : A.U.walk (turn A.E A.s t).d = (A.F t).L := by
  simp only [turn,walk_add,walk_smul]
  rfl

lemma Z_eq (ht : t^2*(1+A.s^2) = 1) : Z (A.F t) A.N (A.w t) = A.fibre := by
  ext x
  rw [z,Plane.v,A.P_apply,A.L_apply,A.fibre_apply,Leaf.w]
  rw [show (A.F t).s = A.s by rfl]
  linear_combination A.y*A.D x*ht

end Leaf

end Principal
end Developable
end Moving
end Heat.Flows
