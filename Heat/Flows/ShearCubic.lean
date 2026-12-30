module

public import Heat.Flows.ShearQuadratic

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

def eval (t c₀ c₁ c₂ c₃ : K) := c₀+t*(c₁+t*(c₂+t*c₃))

def w₀ (S : Frame K) (a : K) := (S.h*S.A-S.D S.A-S.R S.Q)/4 + a*(S.Q-S.h/2-y₀ S)
def w₁ (S : Frame K) (a u : K) :=
  -(S.R S.P+S.A*S.P)/4+a*(S.P/2-y₁ S a)+u*(S.Q-S.h/2-y₀ S)
def w₂ (S : Frame K) (a u : K) := u*(S.P/2-y₁ S a)-a*y₂ S a u
def w₃ (S : Frame K) (a u : K) := -u*y₂ S a u

variable {a u : K} (H : Affine S a u)
include H

omit [CharZero K] in
lemma Affine.w_basic : S.T (w₀ S a) = 0 ∧ S.T (w₁ S a u) = 0 ∧
    S.T (w₂ S a u) = 0 ∧ S.T (w₃ S a u) = 0 := by
  have h := H.basic
  obtain ⟨h₀,h₁,h₂⟩ := H.y_basic
  simp [w₀,w₁,w₂,w₃,Derivation.leibniz_div,Derivation.leibniz,d_two,d_four,h.tP,
    h.tQ,h.th,h.tA,H.base,H.slope,h.preserveR _ h.tP,h.preserveR _ h.tQ,h.preserveD _ h.tA,
    h₀,h₁,h₂]

lemma Affine.product_eq :
    product S = eval (param S) (w₀ S a) (w₁ S a u) (w₂ S a u) (w₃ S a u) := by
  have he := H.trace
  rw [W,H.value,H.y] at he
  have ht : S.z * param S = 1 := mul_inv_cancel₀ H.basic.nz
  unfold product eval w₀ w₁ w₂ w₃
  apply mul_left_cancel₀ H.basic.nz
  linear_combination he/4 + ((S.R S.P+S.A*S.P)/4-(a+u*param S)*S.P/2)*ht

lemma Affine.norm_eq :
    norm S = eval (param S) S.M (S.L-a^2) (-2*a*u) (-u^2) := by
  have he := H.shape
  rw [H.value] at he
  have ht : S.z * param S = 1 := mul_inv_cancel₀ H.basic.nz
  unfold norm eval
  linear_combination param S*he + S.M*ht

end Shear
end Moving
end Heat.Flows
