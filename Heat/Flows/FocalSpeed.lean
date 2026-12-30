module

public import Heat.Flows.FocalSurface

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

lemma ru : S.P.R S.U = -2*S.g*S.U := by
  rw [U,map_add,d_sq,d_sq,h.rx,h.rb,γ]
  ring

lemma tu : S.P.T S.U = 0 := by
  have he := S.P.preserveR _ h.tg
  rw [h.rg,map_sub,Derivation.leibniz_div,map_neg,d_sq,h.tg,d_two,
    Derivation.leibniz,d_two] at he
  simp only [mul_zero,neg_zero,sub_zero,add_zero,zero_sub,
    neg_eq_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

lemma te : S.P.T S.e = 0 := by
  simp [e,h.tu,Derivation.leibniz_div,d_four,h.tg]

lemma ra : S.P.R S.α = -S.α^2-3*S.β^2 := by
  rw [α,map_add,Derivation.leibniz_div,d_two,smul_zero,sub_zero,
    smul_eq_mul,smul_eq_mul,h.rg,h.rx,U]
  ring

lemma rγ : S.P.R S.γ = S.β^2-S.γ^2 := by
  rw [γ,map_sub,Derivation.leibniz_div,d_two,smul_zero,sub_zero,
    smul_eq_mul,smul_eq_mul,h.rg,h.rx,U]
  ring

lemma speed : S.P.normal S.g S.e S.z = 0 := by
  simp only [Base.normal,h.rz,Derivation.leibniz,smul_eq_mul,map_neg,d_two,
    h.ra]
  unfold α e U
  ring

end Flat
end Surface

end Focal
end Heat.Flows
