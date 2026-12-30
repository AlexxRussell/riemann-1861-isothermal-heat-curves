module

public import Heat.Flows.ProportionCompare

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
variable {S : Frame K} {a u c : K}

variable [CharZero K] (h : Law S a u c)
include h

lemma Law.dB : S.D S.B = (S.h-2*m S-S.Q)*S.B := by
  have he := h.scale
  rw [Frame.M,h.zero,map_zero] at he
  linear_combination 2*he

lemma Law.dm : S.D (m S) = (S.h-S.Q)*m S := by
  have he := congrArg S.D h.scale
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dB,h.dcoeff.1,← h.scale] at he
  apply mul_left_cancel₀ h.nonnormal
  linear_combination he

lemma Law.dh : S.D S.h = (-S.h-2*m S-S.Q)*S.h := by
  have he := h.dB
  rw [Frame.B,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.do'] at he
  apply mul_left_cancel₀ h.o_ne
  linear_combination he

lemma Law.rh : S.R S.h = S.D S.f := by
  have he := h.brackets.rd S.O
  simp only [h.basic.tO,h.ro,h.do',Derivation.leibniz,smul_eq_mul,d_two] at he
  apply mul_left_cancel₀ h.o_ne
  linear_combination he/2

lemma Law.dscale : S.D (S.B*c) = -2*c*S.M := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.side.1,h.dB,← h.scale]
  ring

lemma Law.constant : S.D (c*m S) = 0 := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.side.1,h.dm]
  ring

end Proportion
end Shear
end Moving
end Heat.Flows
