module

public import Heat.Flows.ShearLimitTranslation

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


namespace Proportion

open TranslationODE

variable [CharZero K] {P : Patch K} {a u x z : K}

/-- In the affine case the full foliated patch has a fixed ambient
translation. Neither a simple spectrum nor a choice of radical is assumed. -/
theorem affine (h : Affine P.frame a u) (hr : P.Regular) (hi : FiveSquares K)
    (p : Jets P.P P.frame x z) : Symmetry P := by
  rcases h.alternatives with ⟨c,hc,ht,hv⟩|⟨A,B,Q,C,hd,_⟩
  · have hl : Law P.frame a u c := ⟨h,hc,ht,hv,hr.scales.ro,hr.scales.do'⟩
    exact hl.translation hr hi p
  exact h.symmetry hd hr hi.anisotropic p

theorem dichotomy (hr : P.Regular) (hi : FiveSquares K) (hz : P.frame.B ≠ 0)
    (p : Jets P.P P.frame x z) :
    (leading P.frame = 0 ∧ middle P.frame = 0 ∧ last P.frame = 0) ∨ Symmetry P := by
  have hd : Data P.frame := ⟨hr.basic,hr.curvature,hr.basic.no_drift hr.curvature⟩
  rcases hd.dichotomy with he|⟨_,a,b,ha,hb,hv⟩
  · exact .inl he
  rw [div_eq_mul_inv] at hv
  exact .inr (affine (a := a) (u := b) ⟨hd,hz,hr.brackets,ha,hb,hv⟩ hr hi p)

end Proportion
end Shear
end Moving
end Heat.Flows
