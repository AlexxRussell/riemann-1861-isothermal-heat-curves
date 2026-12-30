module

public import Heat.Flows.FocalModes

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {g q : K}

namespace Base.Mode
variable (h : P.Mode g q c x)
include h

/-- Eliminate the ratio of two transverse derivatives without dividing
by the shear or by the longitudinal curvature error. -/
theorem compatible (k₁ : P.Mode g q c y) (hj : P.jac x y ≠ 0) : P.Compatible g c := by
  have he := h.first k₁
  have hd := congrArg P.D he
  simp only [map_add,Derivation.leibniz,smul_eq_mul,d_two,map_zero,
    h.jac_D k₁,h.jet_D k₁] at hd
  unfold Base.Compatible
  apply mul_right_cancel₀ hj
  linear_combination 2*P.shear g c*hd -
    (P.error g c+2*P.D (P.shear g c)-4*c*P.shear g c)*he

end Base.Mode

end Focal
end Heat.Flows
