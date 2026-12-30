module

public import Heat.Flows.ScalarMapSymmetry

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
/-- The branch where the two twisting terms have a basic ratio
after scaling by the varying transverse speed. -/
structure Law (S : Frame K) (a u c : K) : Prop extends Affine S a u where
  nz : c ≠ 0
  tc : S.T c = 0
  ratio : S.V = c*param S*S.β
  ro : S.R S.O = 2*S.f*S.O
  do' : S.D S.O = 2*S.h*S.O

def m (S : Frame K) := S.M/S.B

variable {S : Frame K} {a u c : K}

variable [CharZero K] (h : Law S a u c)
include h

omit [CharZero K] in
lemma Law.tm : S.T (m S) = 0 := by
  simp [m,Derivation.leibniz_div,h.basic.tM,h.basic.tB]

omit [CharZero K] in
lemma Law.scale : S.B*m S = S.M := mul_div_cancel₀ _ h.nonnormal

omit [CharZero K] in
lemma Law.zt : S.z*param S = 1 := mul_inv_cancel₀ h.basic.nz

omit [CharZero K] in
lemma Law.h_ne : S.h ≠ 0 := by
  intro he
  exact h.nonnormal (by rw [Frame.B,he,mul_zero])

omit [CharZero K] in
lemma Law.o_ne : S.O ≠ 0 := by
  intro he
  exact h.nonnormal (by rw [Frame.B,he,zero_mul])

omit [CharZero K] in
lemma Law.det : product S = c*norm S := by
  rw [product,norm,h.ratio]
  ring

omit h [CharZero K] in
lemma F_eq (S : Frame K) : S.F = S.P*param S+S.Q := by rw [Frame.F,div_eq_mul_inv,param]

end Proportion
end Shear
end Moving
end Heat.Flows
