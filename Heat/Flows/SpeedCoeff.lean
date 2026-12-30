module

public import Heat.Flows.SpeedInverse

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

lemma regN : Reg S.τ S.u S.N (S.d*4) := by
  have he : S.N = S.u*(S.u*S.D S.L) + S.u*S.D S.M + S.d*S.J := by
    rw [Data.N,Data.side,Data.J]
    linear_combination (S.u*S.D S.M + S.d*S.u*S.M + 4*S.d*(S.u*S.w+1))*h.uw
  rw [he]
  simpa only [zero_add] using (((h.basic (h.preserveD _ h.tL)).erase.erase).add
    (h.basic (h.preserveD _ h.tM)).erase).add ((h.basic h.td).mul h.regJ)

lemma regRate : Reg S.τ S.u (S.R S.c/S.c) (S.R S.c/S.c) := by
  apply h.basic
  rw [Derivation.leibniz_div,h.tc,h.preserveR _ h.tc]
  simp

omit h in
lemma inverse_basic (_h : Laws S) : Reg S.τ S.u (2:K)⁻¹ 2⁻¹ :=
  .basic (by rw [Derivation.leibniz_inv,d_two,smul_zero])

omit h in
lemma label (_h : Laws S) : First S.τ S.u S.p S.p 0 1 := First.label _ _ _
omit h in
lemma four (_h : Laws S) : Reg S.τ S.u 4 4 := .basic (d_four _)
omit h in
lemma two (_h : Laws S) : Reg S.τ S.u 2 2 := .two _ _
omit h in
lemma one (_h : Laws S) : Reg S.τ S.u 1 1 := .one _ _

end Laws

end Speed
end Heat.Flows
