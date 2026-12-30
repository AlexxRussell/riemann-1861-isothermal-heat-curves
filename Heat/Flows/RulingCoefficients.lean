module

public import Heat.Flows.RulingTransverse

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
variable [CharZero K]
variable {S : Frame K} {a u A B Q C : K}

variable {δ : Derivation ℤ K K} {t c₀ c₁ c₂ c₃ k : K}

/-- Compare the two highest terms in a factorization into linear factors. -/
lemma top_two (ht : δ t = 1) (h₀ : δ c₀ = 0) (h₁ : δ c₁ = 0)
    (h₂ : δ c₂ = 0) (h₃ : δ c₃ = 0) (hk : δ k = 0)
    (ha : δ A = 0) (hb : δ B = 0) (hq : δ Q = 0)
    (he : eval t c₀ c₁ c₂ c₃ = k*(t-Q)*(t-A)*(t-B)) :
    c₃ = k ∧ c₂ = -k*(Q+A+B) := by
  let e₀ := -k*Q*A*B
  let e₁ := k*(Q*A+A*B+B*Q)
  let e₂ := -k*(Q+A+B)
  have hd := (derivatives ht h₀ h₁ h₂ h₃).2
  have hf := (derivatives ht (c₀ := e₀) (c₁ := e₁) (c₂ := e₂)
    (by simp [e₀,Derivation.leibniz,ha,hb,hq,hk])
    (by simp [e₁,Derivation.leibniz,ha,hb,hq,hk])
    (by simp [e₂,Derivation.leibniz,ha,hb,hq,hk]) hk).2
  have hw : eval t c₀ c₁ c₂ c₃ = eval t e₀ e₁ e₂ k := by
    rw [he]
    unfold eval e₀ e₁ e₂
    ring
  rw [hw] at hd
  have hx := hd.2.1.symm.trans hf.2.1
  have hy := hd.1.symm.trans hf.1
  change c₃ = k ∧ c₂ = e₂
  constructor
  · linear_combination hx/6
  linear_combination (hy-t*hx)/2

end Shear
end Moving
end Heat.Flows
