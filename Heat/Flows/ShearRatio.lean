module

public import Heat.Flows.ShearRigidity
public import Heat.Flows.ShearResidual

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

namespace Cubic

variable {δ : Derivation ℤ K K}
  {n m b d w x y z p q r s : K}

variable {c u v : K} (h : Rates δ n w c u v)
include h

omit [CharZero K] in
lemma Rates.second : δ (δ n) = 2*n*(u^2+2*u*v) := by
  rw [h.first]
  simp only [Derivation.leibniz,map_add,d_two,smul_eq_mul,h.first,h.left,h.right]
  ring

omit [CharZero K] in
lemma Rates.change (hn : n ≠ 0) : δ (δ c) = -2*u*δ c := by
  have he := h.derivative
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.first] at he
  apply mul_left_cancel₀ hn
  linear_combination he

omit [CharZero K] in
lemma Rates.constant (hn : n ≠ 0) (hu : u ≠ 0) :
    δ (c + δ c/u) = 0 ∧ δ (-δ c/u^2) = 0 := by
  simp only [map_add,Derivation.leibniz_div,map_neg,d_sq,h.change hn,h.left,← inv_pow]
  constructor
  · field_simp
    ring_nf
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hu,one_pow,mul_one,sub_self]
  field_simp
  ring

end Cubic

variable {a u : K}

def drift (S : Frame K) (a : K) := S.f+2*a
def rate (S : Frame K) (a u : K) := S.A+2*a+4*u*param S

variable (H : Affine S a u)
include H

omit [CharZero K] in
lemma Affine.ratio {c : K} (he : product S = c*norm S) : S.V = c*param S*S.β := by
  apply mul_left_cancel₀ H.beta_ne
  unfold product norm at he
  linear_combination he

lemma Affine.riccati {c : K} (he : product S = c*norm S) :
    S.R c = (S.B*c-drift S a)*c := by
  have hv := H.ratio he
  have hb := H.rb
  rw [hv,show S.B*S.z*(c*param S*S.β) = S.B*c*S.β by
    rw [param]
    have hn := H.basic.nz
    field_simp] at hb
  have ht := congrArg S.R hv
  rw [H.rv] at ht
  simp only [Derivation.leibniz,smul_eq_mul,hv,hb,H.rparam,H.value] at ht
  apply mul_left_cancel₀ (mul_ne_zero H.param_ne H.beta_ne)
  unfold drift
  linear_combination -ht

end Shear
end Moving
end Heat.Flows
