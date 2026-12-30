module

public import Heat.Flows.AxisSystem

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

/-! The rank-one leading form with a transverse linear term.
Write T, L and R for the three entries of the second half-gradient.
Two specializations avoid any condition on irreducibility of the fibres. -/

abbrev Transverse (b c e f m n u v w : ℝ) := System 0 b c 0 e f 0 m n u v w

def face (b c e f m n T L R : ℝ) :=
  let J := m*R-n*L;
  -(J^2) * ((b*m+c*n+T)*J + m*n*(e-f)*T)

set_option maxHeartbeats 2600000 in
lemma face_eq (b c e f m n T L R : ℝ) :
    wedge (M 0) (N b c 0 e f) ![0,m,n] ![T,L,R] 2 = face b c e f m n T L R := by
  unfold face
  expand_wedge
  ring

def detour (b c e f m n v w T : ℝ) :=
  wedge (M 0) (N b c 0 e f) ![1,m,n] ![T,b+v,c+w] 1

def leading (b c e f m n v w : ℝ) :=
  let d := b*n-c*m
  let j := n*v-m*w
  let r := b*(f*m)+c*(e*n)
  let s := (e*n)*w+(f*m)*v
  4*d^3 + 2*d*r + 5*d^2*j + 2*d*s + d*j^2 - m*n*(e-f)*(r+s)

set_option maxHeartbeats 8500000 in
lemma detour_eq (b c e f m n v w : ℝ) :
    detour b c e f m n v w 1 + detour b c e f m n v w (-1) -
      2*detour b c e f m n v w 0 = 2*leading b c e f m n v w := by
  unfold detour leading
  expand_wedge
  ring

end Quadratic.Axis
end Heat.Flows
