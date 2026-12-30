module

public import Heat.Flows.ShearAffine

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

def y₀ (S : Frame K) := S.Q-S.M/S.B
def y₁ (S : Frame K) (a : K) :=
  (2*a^2+(S.f-S.A)*a-2*S.L+S.B*S.P/2-S.R a)/S.B
def y₂ (S : Frame K) (a u : K) := ((2*a+S.f-2*S.A)*u-S.R u)/S.B

variable {a u : K} (H : Affine S a u)
include H

omit [CharZero K] in
lemma Affine.y_basic :
    S.T (y₀ S) = 0 ∧ S.T (y₁ S a) = 0 ∧ S.T (y₂ S a u) = 0 := by
  have h := H.basic
  simp [y₀,y₁,y₂,Derivation.leibniz_div,Derivation.leibniz,d_two,h.tP,h.tQ,h.tM,h.tB,
    h.tf,h.tA,h.tL,H.base,H.slope,h.preserveR _ H.base,h.preserveR _ H.slope]

lemma Affine.y :
    S.Y = y₀ S+param S*(y₁ S a+param S*y₂ S a u) := by
  have h₀ : S.B*y₀ S = S.B*S.Q-S.M := by unfold y₀; rw [mul_sub,mul_div_cancel₀ _ H.nonnormal]
  have h₁ : S.B*y₁ S a = 2*a^2+(S.f-S.A)*a-2*S.L+S.B*S.P/2-S.R a :=
    mul_div_cancel₀ _ H.nonnormal
  have h₂ : S.B*y₂ S a u = (2*a+S.f-2*S.A)*u-S.R u :=
    mul_div_cancel₀ _ H.nonnormal
  have he := H.rx
  rw [H.value,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,H.rparam,H.value] at he
  apply mul_left_cancel₀ (mul_ne_zero H.nonnormal H.basic.nz)
  have ht : S.z * param S = 1 := mul_inv_cancel₀ H.basic.nz
  linear_combination he - S.z*h₀ - S.z*param S*h₁ - S.z*param S^2*h₂ -
    (2*a^2+(S.f-S.A)*a-2*S.L+S.B*S.P/2-S.R a+
      param S*((2*a+S.f-2*S.A)*u-S.R u))*ht

end Shear
end Moving
end Heat.Flows
