module

public import Heat.Flows.FocalSpeed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

namespace Surface
variable {S : Surface K} {a b : K}

namespace Flat
variable (h : S.Flat)
include h
variable [CharZero K]

lemma rj :
    S.P.R S.J = -S.g*S.J -2*S.β^2*S.F - S.P.D S.U/2 - S.x*S.P.D S.g/2 := by
  have hd := h.db
  have hy := h.ry
  rw [α,map_add,Derivation.leibniz_div,d_two,smul_zero,sub_zero,
    smul_eq_mul,smul_eq_mul] at hy
  simp only [J,U,map_add,d_sq,Derivation.leibniz,smul_eq_mul,h.rx,h.rv,h.rb,γ]
  linear_combination S.x*hy + S.β*hd

omit [CharZero K] in
lemma lap_eq : S.lap = S.z*S.F := by
  rw [lap,F,mul_add,mul_div_cancel₀ _ h.nz,mul_comm S.z S.c]

lemma rl : S.P.R S.lap = -2*S.γ*S.lap-4*S.z*S.J-S.P.D S.g*S.z := by
  rw [h.lap_eq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rf,h.rz,α,γ,J]
  ring

lemma rdg : S.P.R (S.P.D S.g) = -S.g*S.P.D S.g - 2*S.P.D S.U := by
  rw [S.P.comm _ h.tg,h.rg,map_sub,Derivation.leibniz_div,map_neg,d_sq,d_two,
    smul_zero,sub_zero,smul_eq_mul,smul_eq_mul,Derivation.leibniz,d_two,smul_zero,
    smul_eq_mul]
  ring

end Flat
end Surface

end Focal
end Heat.Flows
