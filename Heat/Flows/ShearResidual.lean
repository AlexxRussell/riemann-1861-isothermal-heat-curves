module

public import Heat.Flows.ShearExpansion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

variable {a u : K} (H : Affine S a u)
include H

/-- The possible degree-four term cancels through the radial
transport equation. No division by a cubic or choice of roots. -/
lemma Affine.derivatives_residual : Cubic (fibre S) (residual S) := by
  have h := H.basic
  apply times_constant (H.fibre_zero.mpr h.tB) H.nonnormal
  have he : S.R (param S) = (S.A+2*a+2*u*param S)*param S := by
    rw [H.rparam,H.value]
    ring
  rw [H.rw,H.product_eq,expansion _ _ _ _ _ _ _ _ _ he]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := H.w_basic
  have h3 : S.T 3 = 0 := by simpa using S.T.map_natCast 3
  have h6 : S.T 6 = 0 := by simpa using S.T.map_natCast 6
  suffices ∀ {b c d e : K}, S.T b = 0 → S.T c = 0 → S.T d = 0 → S.T e = 0 →
      Cubic (fibre S) (eval (param S) b c d e) by
    apply this <;> simp [Derivation.leibniz,d_two,h3,d_four,h6,h.tf,h.tA,H.base,H.slope,
      h₀,h₁,h₂,h₃,h.preserveR _ h₀,h.preserveR _ h₁,h.preserveR _ h₂,h.preserveR _ h₃]
  exact fun hb hc hd hf => (derivatives H.unit (H.fibre_zero.mpr hb) (H.fibre_zero.mpr hc)
    (H.fibre_zero.mpr hd) (H.fibre_zero.mpr hf)).2.2.2

end Shear
end Moving
end Heat.Flows
