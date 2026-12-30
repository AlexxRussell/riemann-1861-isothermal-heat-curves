module

public import Heat.Flows.SpeedScaled

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {S : Data K}

namespace Laws
variable (h : Laws S)
include h

lemma scaled_p :
    S.δ S.p = S.p*S.logRate + 2*(S.p*S.p)-S.G+S.u*S.f*S.p-S.u^2*S.L+
      (S.u^2*S.c*S.P)/2+S.u*S.c*S.Q-S.y := by
  rw [Data.δ_apply,Data.p,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ru,h.rx,Data.G,Data.y]
  linear_combination S.u*S.c*(S.Q-S.Y)*h.uw

lemma scaled_y :
    S.δ S.y = (S.logRate + S.u*(S.R S.c/S.c))*S.y + S.c*S.u^2*S.R S.Y := by
  have he : S.R S.c / S.c * S.c = S.R S.c := by
    by_cases hc : S.c = 0
    · simp [hc]
    exact div_mul_cancel₀ _ hc
  rw [Data.δ_apply,Data.y,Derivation.leibniz,Derivation.leibniz,h.ru]
  simp only [smul_eq_mul]
  linear_combination -S.u^2*S.Y*he

lemma scaled_m : S.m = 2*(S.p*S.y) + (S.u*(S.R S.c/S.c-S.r))*S.y -
    S.δ S.y - S.u*(S.u*(S.c*S.e)) - S.u*(2*S.c*S.d) - 2*S.v := by
  rw [Data.m,h.dy,h.scaled_y,Data.logRate,Data.y,Data.v]
  linear_combination (-2*S.c*S.u*S.d-4*S.c*S.u*S.Y)*h.uw

end Laws

end Speed
end Heat.Flows
