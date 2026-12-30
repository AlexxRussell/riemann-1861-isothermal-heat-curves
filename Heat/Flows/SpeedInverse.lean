module

public import Heat.Flows.SpeedSum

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

lemma ru : S.R S.u = S.logRate := by
  have he : S.R S.u = -S.u^2 * S.R S.w := by
    rw [Data.u,Derivation.leibniz_inv,smul_eq_mul]
  rw [he,h.rw₀,Data.logRate,Data.p]
  linear_combination (4*S.u*S.w+4+2*S.u*S.x-S.u*S.r)*h.uw

lemma logRate : First S.τ S.u S.p S.logRate 4 2 := by
  have ha := (h.basic h.tr).erase
  have h₄ : Reg S.τ S.u 4 4 := .basic (d_four _)
  exact ⟨4-S.u*S.r,2,by simpa only [sub_zero] using h₄.sub ha,.two _ _,by rw [Data.logRate]; ring⟩

lemma scaling : Scaling S.τ S.δ S.u S.p := by
  refine ⟨h.coord,?_,?_⟩
  · intro y hy
    rw [Data.τ_apply] at hy
    have ht := (mul_eq_zero.mp hy).resolve_left (inv_ne_zero h.tu)
    rw [Data.δ_apply]
    exact (h.basic (h.preserveR _ ht)).erase
  rw [Data.δ_apply,h.ru]
  exact h.logRate.erase

lemma regG : Reg S.τ S.u S.G 2 := by
  have hh : S.G = S.u^2*S.L + S.u*S.M + 2 := by
    rw [Data.G,Data.U]
    linear_combination (S.u*S.M+2*S.u*S.w+2)*h.uw
  rw [hh]
  have hg := (((h.basic h.tL).erase.erase).add (h.basic h.tM).erase).add (Reg.two S.τ S.u)
  simpa only [zero_add,← mul_assoc,← pow_two] using hg

lemma regF : Reg S.τ S.u S.F S.Q := by
  rw [Data.F,mul_comm S.P]
  simpa using (h.basic h.tP).erase.add (h.basic h.tQ)

lemma regJ : Reg S.τ S.u S.J 4 := by
  rw [Data.J,mul_comm S.M]
  simpa using (h.basic h.tM).erase.add (show Reg S.τ S.u 4 4 from .basic (d_four _))

end Laws

end Speed
end Heat.Flows
