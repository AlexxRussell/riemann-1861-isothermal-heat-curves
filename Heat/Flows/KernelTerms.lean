module

public import Heat.Flows.AxisSystem

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

/-! An indefinite member with a one-dimensional kernel forces the
other leading form to leave its kernel invariant. Only the line
identity at infinity is used here. -/

set_option maxHeartbeats 3000000 in
lemma off_y (k c d e f z : ℝ) :
    wedge (M k) (N 0 c d e f) ![0,k,0] ![c*z,e+d*z,d+f*z] 2 =
      c*k^3*z*(d+f*z)^2*(k-1)*(-d*k+d+f*z) := by
  expand_wedge
  ring

set_option maxHeartbeats 3000000 in
lemma off_x (k d e f z : ℝ) :
    wedge (M k) (N 0 0 d e f) ![1,0,0] ![0,d*z,f*z] 2 =
      d*k*z*(f*z)^2*(k-1)*(f*k*z) := by
  expand_wedge
  ring

set_option maxHeartbeats 3000000 in
lemma last_c (k c e z : ℝ) :
    wedge (M k) (N 0 c 0 e 0) ![1,k,0] ![c*z,e,c] 1 =
      c^3*k*(k-1)*(2*c*k*z-e)^2 := by
  expand_wedge
  ring

set_option maxHeartbeats 3000000 in
lemma last_d (k d e z : ℝ) :
    wedge (M k) (N 0 0 d e 0) ![1,k,0] ![0,e+d*z,d] 1 =
      d^3*k*(k-1)*(2*d*z+e)^2 := by
  expand_wedge
  ring

end Quadratic.Axis
end Heat.Flows
