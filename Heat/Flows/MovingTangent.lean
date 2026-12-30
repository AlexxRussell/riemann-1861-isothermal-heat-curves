module

public import Heat.Flows.MovingNormal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {S : Frame K} {E : Triad K}

namespace Connection
variable (h : Connection E S)
include h

variable (k : Brackets S)
include k

lemma db : S.D S.β = S.T S.α+S.h*S.β-(S.α-S.γ)*S.V-2*S.β*(S.F-S.Y) := by
  have he := congrArg (coord S.z E.d) (k.dt' E.r)
  simp only [h.dr,h.tr,h.alongT,h.alongD,map_sub,map_smul,smul_eq_mul,h.m.proj_d] at he
  linear_combination he

lemma tb : S.T S.β = S.D S.γ-S.h*S.γ-(S.α-S.γ)*(S.F-S.Y)+2*S.β*S.V := by
  have he := congrArg (coord S.z E.t) (k.dt' E.r)
  simp only [h.dr,h.tr,h.alongT,h.alongD,map_sub,map_smul,smul_eq_mul,h.m.proj_t] at he
  linear_combination -he

lemma rf : S.R S.F-S.R S.Y-S.h*S.γ+S.T S.β-(S.α-S.γ)*(S.F-S.Y) = 0 := by
  have he := congrArg (coord S.z E.t) (k.rt' E.d)
  simp only [h.rd,h.td,h.alongR,h.alongT,map_sub,map_smul,smul_eq_mul,h.m.proj_t,
    map_neg] at he
  linear_combination he

omit h in
lemma comm [CharZero K] (b : Basic S) : S.R S.Y + S.D S.α = -2*S.β*S.V := by
  have he := k.rd S.z
  rw [b.dz,b.rz,b.tz] at he
  simp only [Derivation.leibniz,smul_eq_mul,map_neg,d_two,b.rz,b.dz] at he
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:K) ≠ 0) b.nz)
  linear_combination he

theorem flat [CharZero K] (b : Basic S) : Curvature S :=
  ⟨h.ra k b.dz,h.rb k,h.rg k,h.db k,h.tb k,comm k b,h.rf k⟩

end Connection

end Moving
end Heat.Flows
